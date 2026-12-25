import OMAReductions.R_oeis_a154723_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a154723.R1.H2.R1 at n = 2301 (cases in [2152, 2301]). -/

namespace OMA.R_oeis_a154723_R1_H2_R1_H2_R1

open OMA.S_oeis_a154723

private theorem exists_2152 (h3 : 2152 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2152 ∧ 2152 < b ∧ a + b = 2 * 2152 :=
  ⟨2143, 2161, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2153 (h3 : 2153 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2153 ∧ 2153 < b ∧ a + b = 2 * 2153 :=
  absurd (by decide) h3
private theorem exists_2154 (h3 : 2154 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2154 ∧ 2154 < b ∧ a + b = 2 * 2154 :=
  ⟨2129, 2179, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2155 (h3 : 2155 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2155 ∧ 2155 < b ∧ a + b = 2 * 2155 :=
  ⟨2131, 2179, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2156 (h3 : 2156 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2156 ∧ 2156 < b ∧ a + b = 2 * 2156 :=
  absurd (by decide) h3
private theorem exists_2157 (h3 : 2157 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2157 ∧ 2157 < b ∧ a + b = 2 * 2157 :=
  ⟨2153, 2161, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2158 (h3 : 2158 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2158 ∧ 2158 < b ∧ a + b = 2 * 2158 :=
  ⟨2137, 2179, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2159 (h3 : 2159 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2159 ∧ 2159 < b ∧ a + b = 2 * 2159 :=
  absurd (by decide) h3
private theorem exists_2160 (h3 : 2160 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2160 ∧ 2160 < b ∧ a + b = 2 * 2160 :=
  ⟨2141, 2179, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2161 (h3 : 2161 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2161 ∧ 2161 < b ∧ a + b = 2 * 2161 :=
  ⟨2143, 2179, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2162 (h3 : 2162 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2162 ∧ 2162 < b ∧ a + b = 2 * 2162 :=
  absurd (by decide) h3
private theorem exists_2163 (h3 : 2163 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2163 ∧ 2163 < b ∧ a + b = 2 * 2163 :=
  ⟨2113, 2213, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2164 (h3 : 2164 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2164 ∧ 2164 < b ∧ a + b = 2 * 2164 :=
  ⟨2089, 2239, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2165 (h3 : 2165 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2165 ∧ 2165 < b ∧ a + b = 2 * 2165 :=
  absurd (by decide) h3
private theorem exists_2166 (h3 : 2166 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2166 ∧ 2166 < b ∧ a + b = 2 * 2166 :=
  ⟨2153, 2179, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2167 (h3 : 2167 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2167 ∧ 2167 < b ∧ a + b = 2 * 2167 :=
  ⟨2131, 2203, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2168 (h3 : 2168 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2168 ∧ 2168 < b ∧ a + b = 2 * 2168 :=
  absurd (by decide) h3
private theorem exists_2169 (h3 : 2169 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2169 ∧ 2169 < b ∧ a + b = 2 * 2169 :=
  ⟨2131, 2207, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2170 (h3 : 2170 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2170 ∧ 2170 < b ∧ a + b = 2 * 2170 :=
  ⟨2161, 2179, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2171 (h3 : 2171 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2171 ∧ 2171 < b ∧ a + b = 2 * 2171 :=
  absurd (by decide) h3
private theorem exists_2172 (h3 : 2172 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2172 ∧ 2172 < b ∧ a + b = 2 * 2172 :=
  ⟨2141, 2203, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2173 (h3 : 2173 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2173 ∧ 2173 < b ∧ a + b = 2 * 2173 :=
  ⟨2143, 2203, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2174 (h3 : 2174 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2174 ∧ 2174 < b ∧ a + b = 2 * 2174 :=
  absurd (by decide) h3
private theorem exists_2175 (h3 : 2175 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2175 ∧ 2175 < b ∧ a + b = 2 * 2175 :=
  ⟨2143, 2207, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2176 (h3 : 2176 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2176 ∧ 2176 < b ∧ a + b = 2 * 2176 :=
  ⟨2131, 2221, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2177 (h3 : 2177 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2177 ∧ 2177 < b ∧ a + b = 2 * 2177 :=
  absurd (by decide) h3
private theorem exists_2178 (h3 : 2178 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2178 ∧ 2178 < b ∧ a + b = 2 * 2178 :=
  ⟨2153, 2203, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2179 (h3 : 2179 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2179 ∧ 2179 < b ∧ a + b = 2 * 2179 :=
  ⟨2137, 2221, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2180 (h3 : 2180 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2180 ∧ 2180 < b ∧ a + b = 2 * 2180 :=
  absurd (by decide) h3
private theorem exists_2181 (h3 : 2181 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2181 ∧ 2181 < b ∧ a + b = 2 * 2181 :=
  ⟨2141, 2221, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2182 (h3 : 2182 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2182 ∧ 2182 < b ∧ a + b = 2 * 2182 :=
  ⟨2161, 2203, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2183 (h3 : 2183 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2183 ∧ 2183 < b ∧ a + b = 2 * 2183 :=
  absurd (by decide) h3
private theorem exists_2184 (h3 : 2184 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2184 ∧ 2184 < b ∧ a + b = 2 * 2184 :=
  ⟨2161, 2207, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2185 (h3 : 2185 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2185 ∧ 2185 < b ∧ a + b = 2 * 2185 :=
  ⟨2131, 2239, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2186 (h3 : 2186 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2186 ∧ 2186 < b ∧ a + b = 2 * 2186 :=
  absurd (by decide) h3
private theorem exists_2187 (h3 : 2187 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2187 ∧ 2187 < b ∧ a + b = 2 * 2187 :=
  ⟨2161, 2213, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2188 (h3 : 2188 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2188 ∧ 2188 < b ∧ a + b = 2 * 2188 :=
  ⟨2137, 2239, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2189 (h3 : 2189 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2189 ∧ 2189 < b ∧ a + b = 2 * 2189 :=
  absurd (by decide) h3
private theorem exists_2190 (h3 : 2190 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2190 ∧ 2190 < b ∧ a + b = 2 * 2190 :=
  ⟨2143, 2237, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2191 (h3 : 2191 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2191 ∧ 2191 < b ∧ a + b = 2 * 2191 :=
  ⟨2179, 2203, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2192 (h3 : 2192 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2192 ∧ 2192 < b ∧ a + b = 2 * 2192 :=
  absurd (by decide) h3
private theorem exists_2193 (h3 : 2193 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2193 ∧ 2193 < b ∧ a + b = 2 * 2193 :=
  ⟨2179, 2207, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2194 (h3 : 2194 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2194 ∧ 2194 < b ∧ a + b = 2 * 2194 :=
  ⟨2137, 2251, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2195 (h3 : 2195 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2195 ∧ 2195 < b ∧ a + b = 2 * 2195 :=
  absurd (by decide) h3
private theorem exists_2196 (h3 : 2196 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2196 ∧ 2196 < b ∧ a + b = 2 * 2196 :=
  ⟨2179, 2213, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2197 (h3 : 2197 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2197 ∧ 2197 < b ∧ a + b = 2 * 2197 :=
  ⟨2143, 2251, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2198 (h3 : 2198 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2198 ∧ 2198 < b ∧ a + b = 2 * 2198 :=
  absurd (by decide) h3
private theorem exists_2199 (h3 : 2199 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2199 ∧ 2199 < b ∧ a + b = 2 * 2199 :=
  ⟨2161, 2237, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2200 (h3 : 2200 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2200 ∧ 2200 < b ∧ a + b = 2 * 2200 :=
  ⟨2179, 2221, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2201 (h3 : 2201 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2201 ∧ 2201 < b ∧ a + b = 2 * 2201 :=
  absurd (by decide) h3
private theorem exists_2202 (h3 : 2202 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2202 ∧ 2202 < b ∧ a + b = 2 * 2202 :=
  ⟨2161, 2243, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2203 (h3 : 2203 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2203 ∧ 2203 < b ∧ a + b = 2 * 2203 :=
  ⟨2137, 2269, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2204 (h3 : 2204 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2204 ∧ 2204 < b ∧ a + b = 2 * 2204 :=
  absurd (by decide) h3
private theorem exists_2205 (h3 : 2205 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2205 ∧ 2205 < b ∧ a + b = 2 * 2205 :=
  ⟨2203, 2207, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2206 (h3 : 2206 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2206 ∧ 2206 < b ∧ a + b = 2 * 2206 :=
  ⟨2161, 2251, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2207 (h3 : 2207 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2207 ∧ 2207 < b ∧ a + b = 2 * 2207 :=
  absurd (by decide) h3
private theorem exists_2208 (h3 : 2208 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2208 ∧ 2208 < b ∧ a + b = 2 * 2208 :=
  ⟨2203, 2213, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2209 (h3 : 2209 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2209 ∧ 2209 < b ∧ a + b = 2 * 2209 :=
  ⟨2179, 2239, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2210 (h3 : 2210 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2210 ∧ 2210 < b ∧ a + b = 2 * 2210 :=
  absurd (by decide) h3
private theorem exists_2211 (h3 : 2211 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2211 ∧ 2211 < b ∧ a + b = 2 * 2211 :=
  ⟨2179, 2243, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2212 (h3 : 2212 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2212 ∧ 2212 < b ∧ a + b = 2 * 2212 :=
  ⟨2203, 2221, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2213 (h3 : 2213 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2213 ∧ 2213 < b ∧ a + b = 2 * 2213 :=
  absurd (by decide) h3
private theorem exists_2214 (h3 : 2214 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2214 ∧ 2214 < b ∧ a + b = 2 * 2214 :=
  ⟨2207, 2221, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2215 (h3 : 2215 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2215 ∧ 2215 < b ∧ a + b = 2 * 2215 :=
  ⟨2179, 2251, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2216 (h3 : 2216 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2216 ∧ 2216 < b ∧ a + b = 2 * 2216 :=
  absurd (by decide) h3
private theorem exists_2217 (h3 : 2217 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2217 ∧ 2217 < b ∧ a + b = 2 * 2217 :=
  ⟨2213, 2221, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2218 (h3 : 2218 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2218 ∧ 2218 < b ∧ a + b = 2 * 2218 :=
  ⟨2143, 2293, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2219 (h3 : 2219 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2219 ∧ 2219 < b ∧ a + b = 2 * 2219 :=
  absurd (by decide) h3
private theorem exists_2220 (h3 : 2220 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2220 ∧ 2220 < b ∧ a + b = 2 * 2220 :=
  ⟨2203, 2237, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2221 (h3 : 2221 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2221 ∧ 2221 < b ∧ a + b = 2 * 2221 :=
  ⟨2203, 2239, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2222 (h3 : 2222 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2222 ∧ 2222 < b ∧ a + b = 2 * 2222 :=
  absurd (by decide) h3
private theorem exists_2223 (h3 : 2223 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2223 ∧ 2223 < b ∧ a + b = 2 * 2223 :=
  ⟨2207, 2239, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2224 (h3 : 2224 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2224 ∧ 2224 < b ∧ a + b = 2 * 2224 :=
  ⟨2179, 2269, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2225 (h3 : 2225 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2225 ∧ 2225 < b ∧ a + b = 2 * 2225 :=
  absurd (by decide) h3
private theorem exists_2226 (h3 : 2226 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2226 ∧ 2226 < b ∧ a + b = 2 * 2226 :=
  ⟨2213, 2239, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2227 (h3 : 2227 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2227 ∧ 2227 < b ∧ a + b = 2 * 2227 :=
  ⟨2203, 2251, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2228 (h3 : 2228 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2228 ∧ 2228 < b ∧ a + b = 2 * 2228 :=
  absurd (by decide) h3
private theorem exists_2229 (h3 : 2229 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2229 ∧ 2229 < b ∧ a + b = 2 * 2229 :=
  ⟨2221, 2237, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2230 (h3 : 2230 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2230 ∧ 2230 < b ∧ a + b = 2 * 2230 :=
  ⟨2221, 2239, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2231 (h3 : 2231 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2231 ∧ 2231 < b ∧ a + b = 2 * 2231 :=
  absurd (by decide) h3
private theorem exists_2232 (h3 : 2232 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2232 ∧ 2232 < b ∧ a + b = 2 * 2232 :=
  ⟨2221, 2243, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2233 (h3 : 2233 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2233 ∧ 2233 < b ∧ a + b = 2 * 2233 :=
  ⟨2179, 2287, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2234 (h3 : 2234 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2234 ∧ 2234 < b ∧ a + b = 2 * 2234 :=
  absurd (by decide) h3
private theorem exists_2235 (h3 : 2235 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2235 ∧ 2235 < b ∧ a + b = 2 * 2235 :=
  ⟨2203, 2267, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2236 (h3 : 2236 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2236 ∧ 2236 < b ∧ a + b = 2 * 2236 :=
  ⟨2221, 2251, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2237 (h3 : 2237 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2237 ∧ 2237 < b ∧ a + b = 2 * 2237 :=
  absurd (by decide) h3
private theorem exists_2238 (h3 : 2238 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2238 ∧ 2238 < b ∧ a + b = 2 * 2238 :=
  ⟨2237, 2239, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2239 (h3 : 2239 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2239 ∧ 2239 < b ∧ a + b = 2 * 2239 :=
  ⟨2137, 2341, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2240 (h3 : 2240 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2240 ∧ 2240 < b ∧ a + b = 2 * 2240 :=
  absurd (by decide) h3
private theorem exists_2241 (h3 : 2241 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2241 ∧ 2241 < b ∧ a + b = 2 * 2241 :=
  ⟨2239, 2243, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2242 (h3 : 2242 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2242 ∧ 2242 < b ∧ a + b = 2 * 2242 :=
  ⟨2203, 2281, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2243 (h3 : 2243 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2243 ∧ 2243 < b ∧ a + b = 2 * 2243 :=
  absurd (by decide) h3
private theorem exists_2244 (h3 : 2244 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2244 ∧ 2244 < b ∧ a + b = 2 * 2244 :=
  ⟨2237, 2251, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2245 (h3 : 2245 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2245 ∧ 2245 < b ∧ a + b = 2 * 2245 :=
  ⟨2239, 2251, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2246 (h3 : 2246 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2246 ∧ 2246 < b ∧ a + b = 2 * 2246 :=
  absurd (by decide) h3
private theorem exists_2247 (h3 : 2247 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2247 ∧ 2247 < b ∧ a + b = 2 * 2247 :=
  ⟨2243, 2251, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2248 (h3 : 2248 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2248 ∧ 2248 < b ∧ a + b = 2 * 2248 :=
  ⟨2203, 2293, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2249 (h3 : 2249 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2249 ∧ 2249 < b ∧ a + b = 2 * 2249 :=
  absurd (by decide) h3
private theorem exists_2250 (h3 : 2250 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2250 ∧ 2250 < b ∧ a + b = 2 * 2250 :=
  ⟨2213, 2287, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2251 (h3 : 2251 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2251 ∧ 2251 < b ∧ a + b = 2 * 2251 :=
  ⟨2221, 2281, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2252 (h3 : 2252 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2252 ∧ 2252 < b ∧ a + b = 2 * 2252 :=
  absurd (by decide) h3
private theorem exists_2253 (h3 : 2253 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2253 ∧ 2253 < b ∧ a + b = 2 * 2253 :=
  ⟨2239, 2267, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2254 (h3 : 2254 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2254 ∧ 2254 < b ∧ a + b = 2 * 2254 :=
  ⟨2239, 2269, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2255 (h3 : 2255 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2255 ∧ 2255 < b ∧ a + b = 2 * 2255 :=
  absurd (by decide) h3
private theorem exists_2256 (h3 : 2256 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2256 ∧ 2256 < b ∧ a + b = 2 * 2256 :=
  ⟨2243, 2269, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2257 (h3 : 2257 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2257 ∧ 2257 < b ∧ a + b = 2 * 2257 :=
  ⟨2221, 2293, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2258 (h3 : 2258 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2258 ∧ 2258 < b ∧ a + b = 2 * 2258 :=
  absurd (by decide) h3
private theorem exists_2259 (h3 : 2259 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2259 ∧ 2259 < b ∧ a + b = 2 * 2259 :=
  ⟨2251, 2267, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2260 (h3 : 2260 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2260 ∧ 2260 < b ∧ a + b = 2 * 2260 :=
  ⟨2251, 2269, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2261 (h3 : 2261 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2261 ∧ 2261 < b ∧ a + b = 2 * 2261 :=
  absurd (by decide) h3
private theorem exists_2262 (h3 : 2262 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2262 ∧ 2262 < b ∧ a + b = 2 * 2262 :=
  ⟨2251, 2273, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2263 (h3 : 2263 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2263 ∧ 2263 < b ∧ a + b = 2 * 2263 :=
  ⟨2239, 2287, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2264 (h3 : 2264 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2264 ∧ 2264 < b ∧ a + b = 2 * 2264 :=
  absurd (by decide) h3
private theorem exists_2265 (h3 : 2265 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2265 ∧ 2265 < b ∧ a + b = 2 * 2265 :=
  ⟨2243, 2287, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2266 (h3 : 2266 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2266 ∧ 2266 < b ∧ a + b = 2 * 2266 :=
  ⟨2251, 2281, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2267 (h3 : 2267 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2267 ∧ 2267 < b ∧ a + b = 2 * 2267 :=
  absurd (by decide) h3
private theorem exists_2268 (h3 : 2268 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2268 ∧ 2268 < b ∧ a + b = 2 * 2268 :=
  ⟨2267, 2269, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2269 (h3 : 2269 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2269 ∧ 2269 < b ∧ a + b = 2 * 2269 :=
  ⟨2251, 2287, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2270 (h3 : 2270 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2270 ∧ 2270 < b ∧ a + b = 2 * 2270 :=
  absurd (by decide) h3
private theorem exists_2271 (h3 : 2271 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2271 ∧ 2271 < b ∧ a + b = 2 * 2271 :=
  ⟨2269, 2273, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2272 (h3 : 2272 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2272 ∧ 2272 < b ∧ a + b = 2 * 2272 :=
  ⟨2251, 2293, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2273 (h3 : 2273 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2273 ∧ 2273 < b ∧ a + b = 2 * 2273 :=
  absurd (by decide) h3
private theorem exists_2274 (h3 : 2274 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2274 ∧ 2274 < b ∧ a + b = 2 * 2274 :=
  ⟨2267, 2281, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2275 (h3 : 2275 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2275 ∧ 2275 < b ∧ a + b = 2 * 2275 :=
  ⟨2269, 2281, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2276 (h3 : 2276 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2276 ∧ 2276 < b ∧ a + b = 2 * 2276 :=
  absurd (by decide) h3
private theorem exists_2277 (h3 : 2277 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2277 ∧ 2277 < b ∧ a + b = 2 * 2277 :=
  ⟨2273, 2281, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2278 (h3 : 2278 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2278 ∧ 2278 < b ∧ a + b = 2 * 2278 :=
  ⟨2269, 2287, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2279 (h3 : 2279 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2279 ∧ 2279 < b ∧ a + b = 2 * 2279 :=
  absurd (by decide) h3
private theorem exists_2280 (h3 : 2280 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2280 ∧ 2280 < b ∧ a + b = 2 * 2280 :=
  ⟨2273, 2287, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2281 (h3 : 2281 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2281 ∧ 2281 < b ∧ a + b = 2 * 2281 :=
  ⟨2269, 2293, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2282 (h3 : 2282 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2282 ∧ 2282 < b ∧ a + b = 2 * 2282 :=
  absurd (by decide) h3
private theorem exists_2283 (h3 : 2283 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2283 ∧ 2283 < b ∧ a + b = 2 * 2283 :=
  ⟨2273, 2293, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2284 (h3 : 2284 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2284 ∧ 2284 < b ∧ a + b = 2 * 2284 :=
  ⟨2281, 2287, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2285 (h3 : 2285 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2285 ∧ 2285 < b ∧ a + b = 2 * 2285 :=
  absurd (by decide) h3
private theorem exists_2286 (h3 : 2286 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2286 ∧ 2286 < b ∧ a + b = 2 * 2286 :=
  ⟨2239, 2333, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2287 (h3 : 2287 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2287 ∧ 2287 < b ∧ a + b = 2 * 2287 :=
  ⟨2281, 2293, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2288 (h3 : 2288 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2288 ∧ 2288 < b ∧ a + b = 2 * 2288 :=
  absurd (by decide) h3
private theorem exists_2289 (h3 : 2289 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2289 ∧ 2289 < b ∧ a + b = 2 * 2289 :=
  ⟨2281, 2297, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2290 (h3 : 2290 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2290 ∧ 2290 < b ∧ a + b = 2 * 2290 :=
  ⟨2287, 2293, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2291 (h3 : 2291 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2291 ∧ 2291 < b ∧ a + b = 2 * 2291 :=
  absurd (by decide) h3
private theorem exists_2292 (h3 : 2292 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2292 ∧ 2292 < b ∧ a + b = 2 * 2292 :=
  ⟨2287, 2297, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2293 (h3 : 2293 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2293 ∧ 2293 < b ∧ a + b = 2 * 2293 :=
  ⟨2239, 2347, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2294 (h3 : 2294 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2294 ∧ 2294 < b ∧ a + b = 2 * 2294 :=
  absurd (by decide) h3
private theorem exists_2295 (h3 : 2295 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2295 ∧ 2295 < b ∧ a + b = 2 * 2295 :=
  ⟨2293, 2297, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2296 (h3 : 2296 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2296 ∧ 2296 < b ∧ a + b = 2 * 2296 :=
  ⟨2281, 2311, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2297 (h3 : 2297 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2297 ∧ 2297 < b ∧ a + b = 2 * 2297 :=
  absurd (by decide) h3
private theorem exists_2298 (h3 : 2298 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2298 ∧ 2298 < b ∧ a + b = 2 * 2298 :=
  ⟨2287, 2309, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2299 (h3 : 2299 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2299 ∧ 2299 < b ∧ a + b = 2 * 2299 :=
  ⟨2287, 2311, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2300 (h3 : 2300 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2300 ∧ 2300 < b ∧ a + b = 2 * 2300 :=
  absurd (by decide) h3
private theorem exists_2301 (h3 : 2301 % 3 ≠ 2) : ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2301 ∧ 2301 < b ∧ a + b = 2 * 2301 :=
  ⟨2293, 2309, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩

private theorem block_2152_2176 (n : ℕ) (hlo : 2152 ≤ n) (hhi : n ≤ 2176) (h0 : n % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n := by
  interval_cases n
  · exact exists_2152 h0
  · exact exists_2153 h0
  · exact exists_2154 h0
  · exact exists_2155 h0
  · exact exists_2156 h0
  · exact exists_2157 h0
  · exact exists_2158 h0
  · exact exists_2159 h0
  · exact exists_2160 h0
  · exact exists_2161 h0
  · exact exists_2162 h0
  · exact exists_2163 h0
  · exact exists_2164 h0
  · exact exists_2165 h0
  · exact exists_2166 h0
  · exact exists_2167 h0
  · exact exists_2168 h0
  · exact exists_2169 h0
  · exact exists_2170 h0
  · exact exists_2171 h0
  · exact exists_2172 h0
  · exact exists_2173 h0
  · exact exists_2174 h0
  · exact exists_2175 h0
  · exact exists_2176 h0
private theorem block_2177_2201 (n : ℕ) (hlo : 2177 ≤ n) (hhi : n ≤ 2201) (h0 : n % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n := by
  interval_cases n
  · exact exists_2177 h0
  · exact exists_2178 h0
  · exact exists_2179 h0
  · exact exists_2180 h0
  · exact exists_2181 h0
  · exact exists_2182 h0
  · exact exists_2183 h0
  · exact exists_2184 h0
  · exact exists_2185 h0
  · exact exists_2186 h0
  · exact exists_2187 h0
  · exact exists_2188 h0
  · exact exists_2189 h0
  · exact exists_2190 h0
  · exact exists_2191 h0
  · exact exists_2192 h0
  · exact exists_2193 h0
  · exact exists_2194 h0
  · exact exists_2195 h0
  · exact exists_2196 h0
  · exact exists_2197 h0
  · exact exists_2198 h0
  · exact exists_2199 h0
  · exact exists_2200 h0
  · exact exists_2201 h0
private theorem block_2202_2226 (n : ℕ) (hlo : 2202 ≤ n) (hhi : n ≤ 2226) (h0 : n % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n := by
  interval_cases n
  · exact exists_2202 h0
  · exact exists_2203 h0
  · exact exists_2204 h0
  · exact exists_2205 h0
  · exact exists_2206 h0
  · exact exists_2207 h0
  · exact exists_2208 h0
  · exact exists_2209 h0
  · exact exists_2210 h0
  · exact exists_2211 h0
  · exact exists_2212 h0
  · exact exists_2213 h0
  · exact exists_2214 h0
  · exact exists_2215 h0
  · exact exists_2216 h0
  · exact exists_2217 h0
  · exact exists_2218 h0
  · exact exists_2219 h0
  · exact exists_2220 h0
  · exact exists_2221 h0
  · exact exists_2222 h0
  · exact exists_2223 h0
  · exact exists_2224 h0
  · exact exists_2225 h0
  · exact exists_2226 h0
private theorem block_2227_2251 (n : ℕ) (hlo : 2227 ≤ n) (hhi : n ≤ 2251) (h0 : n % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n := by
  interval_cases n
  · exact exists_2227 h0
  · exact exists_2228 h0
  · exact exists_2229 h0
  · exact exists_2230 h0
  · exact exists_2231 h0
  · exact exists_2232 h0
  · exact exists_2233 h0
  · exact exists_2234 h0
  · exact exists_2235 h0
  · exact exists_2236 h0
  · exact exists_2237 h0
  · exact exists_2238 h0
  · exact exists_2239 h0
  · exact exists_2240 h0
  · exact exists_2241 h0
  · exact exists_2242 h0
  · exact exists_2243 h0
  · exact exists_2244 h0
  · exact exists_2245 h0
  · exact exists_2246 h0
  · exact exists_2247 h0
  · exact exists_2248 h0
  · exact exists_2249 h0
  · exact exists_2250 h0
  · exact exists_2251 h0
private theorem block_2252_2276 (n : ℕ) (hlo : 2252 ≤ n) (hhi : n ≤ 2276) (h0 : n % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n := by
  interval_cases n
  · exact exists_2252 h0
  · exact exists_2253 h0
  · exact exists_2254 h0
  · exact exists_2255 h0
  · exact exists_2256 h0
  · exact exists_2257 h0
  · exact exists_2258 h0
  · exact exists_2259 h0
  · exact exists_2260 h0
  · exact exists_2261 h0
  · exact exists_2262 h0
  · exact exists_2263 h0
  · exact exists_2264 h0
  · exact exists_2265 h0
  · exact exists_2266 h0
  · exact exists_2267 h0
  · exact exists_2268 h0
  · exact exists_2269 h0
  · exact exists_2270 h0
  · exact exists_2271 h0
  · exact exists_2272 h0
  · exact exists_2273 h0
  · exact exists_2274 h0
  · exact exists_2275 h0
  · exact exists_2276 h0
private theorem block_2277_2301 (n : ℕ) (hlo : 2277 ≤ n) (hhi : n ≤ 2301) (h0 : n % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n := by
  interval_cases n
  · exact exists_2277 h0
  · exact exists_2278 h0
  · exact exists_2279 h0
  · exact exists_2280 h0
  · exact exists_2281 h0
  · exact exists_2282 h0
  · exact exists_2283 h0
  · exact exists_2284 h0
  · exact exists_2285 h0
  · exact exists_2286 h0
  · exact exists_2287 h0
  · exact exists_2288 h0
  · exact exists_2289 h0
  · exact exists_2290 h0
  · exact exists_2291 h0
  · exact exists_2292 h0
  · exact exists_2293 h0
  · exact exists_2294 h0
  · exact exists_2295 h0
  · exact exists_2296 h0
  · exact exists_2297 h0
  · exact exists_2298 h0
  · exact exists_2299 h0
  · exact exists_2300 h0
  · exact exists_2301 h0

private theorem of_range (n : ℕ) (hlo : 2152 ≤ n) (hN : n ≤ 2301) (h0 : n % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n := by
  rcases Nat.lt_or_ge n 2177 with h2177 | h2177
  · exact block_2152_2176 n hlo (Nat.lt_succ_iff.mp h2177) h0
  rcases Nat.lt_or_ge n 2202 with h2202 | h2202
  · exact block_2177_2201 n h2177 (Nat.lt_succ_iff.mp h2202) h0
  rcases Nat.lt_or_ge n 2227 with h2227 | h2227
  · exact block_2202_2226 n h2202 (Nat.lt_succ_iff.mp h2227) h0
  rcases Nat.lt_or_ge n 2252 with h2252 | h2252
  · exact block_2227_2251 n h2227 (Nat.lt_succ_iff.mp h2252) h0
  rcases Nat.lt_or_ge n 2277 with h2277 | h2277
  · exact block_2252_2276 n h2252 (Nat.lt_succ_iff.mp h2277) h0
  exact block_2277_2301 n h2277 hN h0

def H1 : Prop := ∀ n : ℕ, 2151 < n → n ≤ 2301 → n % 3 ≠ 2 → ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n

def H2 : Prop := ∀ n : ℕ, 2301 < n → n % 3 ≠ 2 → ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 2152 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a154723_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 2301
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a154723_R1_H2_R1_H2_R1
