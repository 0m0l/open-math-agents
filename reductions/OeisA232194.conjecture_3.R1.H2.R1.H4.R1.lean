import OMAReductions.R_OeisA232194_conjecture_3_R1_H2_R1
import Mathlib

/-
  Every n with 2200 < n ≤ 2350: n = x + y with x, y > 0 and nx + y, ny + x prime.
  The leftover is every n > 2350.
-/

namespace OMA.R_OeisA232194_conjecture_3_R1_H2_R1_H4_R1

private theorem exists_2201 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2201 ∧ (2201 * x + y).Prime ∧ (2201 * y + x).Prime :=
  ⟨54, 2147, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2202 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2202 ∧ (2202 * x + y).Prime ∧ (2202 * y + x).Prime :=
  ⟨7, 2195, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2203 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2203 ∧ (2203 * x + y).Prime ∧ (2203 * y + x).Prime :=
  ⟨19, 2184, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2204 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2204 ∧ (2204 * x + y).Prime ∧ (2204 * y + x).Prime :=
  ⟨11, 2193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2205 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2205 ∧ (2205 * x + y).Prime ∧ (2205 * y + x).Prime :=
  ⟨1, 2204, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2206 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2206 ∧ (2206 * x + y).Prime ∧ (2206 * y + x).Prime :=
  ⟨3, 2203, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2207 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2207 ∧ (2207 * x + y).Prime ∧ (2207 * y + x).Prime :=
  ⟨20, 2187, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2208 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2208 ∧ (2208 * x + y).Prime ∧ (2208 * y + x).Prime :=
  ⟨59, 2149, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2209 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2209 ∧ (2209 * x + y).Prime ∧ (2209 * y + x).Prime :=
  ⟨26, 2183, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2210 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2210 ∧ (2210 * x + y).Prime ∧ (2210 * y + x).Prime :=
  ⟨41, 2169, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2211 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2211 ∧ (2211 * x + y).Prime ∧ (2211 * y + x).Prime :=
  ⟨7, 2204, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2212 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2212 ∧ (2212 * x + y).Prime ∧ (2212 * y + x).Prime :=
  ⟨25, 2187, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2213 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2213 ∧ (2213 * x + y).Prime ∧ (2213 * y + x).Prime :=
  ⟨14, 2199, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2214 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2214 ∧ (2214 * x + y).Prime ∧ (2214 * y + x).Prime :=
  ⟨13, 2201, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2215 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2215 ∧ (2215 * x + y).Prime ∧ (2215 * y + x).Prime :=
  ⟨24, 2191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2216 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2216 ∧ (2216 * x + y).Prime ∧ (2216 * y + x).Prime :=
  ⟨47, 2169, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2217 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2217 ∧ (2217 * x + y).Prime ∧ (2217 * y + x).Prime :=
  ⟨55, 2162, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2218 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2218 ∧ (2218 * x + y).Prime ∧ (2218 * y + x).Prime :=
  ⟨9, 2209, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2219 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2219 ∧ (2219 * x + y).Prime ∧ (2219 * y + x).Prime :=
  ⟨51, 2168, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2220 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2220 ∧ (2220 * x + y).Prime ∧ (2220 * y + x).Prime :=
  ⟨49, 2171, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2221 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2221 ∧ (2221 * x + y).Prime ∧ (2221 * y + x).Prime :=
  ⟨13, 2208, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2222 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2222 ∧ (2222 * x + y).Prime ∧ (2222 * y + x).Prime :=
  ⟨17, 2205, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2223 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2223 ∧ (2223 * x + y).Prime ∧ (2223 * y + x).Prime :=
  ⟨14, 2209, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2224 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2224 ∧ (2224 * x + y).Prime ∧ (2224 * y + x).Prime :=
  ⟨5, 2219, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2225 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2225 ∧ (2225 * x + y).Prime ∧ (2225 * y + x).Prime :=
  ⟨2, 2223, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2226 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2226 ∧ (2226 * x + y).Prime ∧ (2226 * y + x).Prime :=
  ⟨23, 2203, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2227 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2227 ∧ (2227 * x + y).Prime ∧ (2227 * y + x).Prime :=
  ⟨11, 2216, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2228 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2228 ∧ (2228 * x + y).Prime ∧ (2228 * y + x).Prime :=
  ⟨83, 2145, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2229 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2229 ∧ (2229 * x + y).Prime ∧ (2229 * y + x).Prime :=
  ⟨46, 2183, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2230 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2230 ∧ (2230 * x + y).Prime ∧ (2230 * y + x).Prime :=
  ⟨67, 2163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2231 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2231 ∧ (2231 * x + y).Prime ∧ (2231 * y + x).Prime :=
  ⟨93, 2138, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2232 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2232 ∧ (2232 * x + y).Prime ∧ (2232 * y + x).Prime :=
  ⟨91, 2141, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2233 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2233 ∧ (2233 * x + y).Prime ∧ (2233 * y + x).Prime :=
  ⟨18, 2215, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2234 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2234 ∧ (2234 * x + y).Prime ∧ (2234 * y + x).Prime :=
  ⟨5, 2229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2235 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2235 ∧ (2235 * x + y).Prime ∧ (2235 * y + x).Prime :=
  ⟨17, 2218, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2236 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2236 ∧ (2236 * x + y).Prime ∧ (2236 * y + x).Prime :=
  ⟨11, 2225, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2237 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2237 ∧ (2237 * x + y).Prime ∧ (2237 * y + x).Prime :=
  ⟨26, 2211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2238 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2238 ∧ (2238 * x + y).Prime ∧ (2238 * y + x).Prime :=
  ⟨13, 2225, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2239 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2239 ∧ (2239 * x + y).Prime ∧ (2239 * y + x).Prime :=
  ⟨6, 2233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2240 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2240 ∧ (2240 * x + y).Prime ∧ (2240 * y + x).Prime :=
  ⟨39, 2201, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2241 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2241 ∧ (2241 * x + y).Prime ∧ (2241 * y + x).Prime :=
  ⟨7, 2234, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2242 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2242 ∧ (2242 * x + y).Prime ∧ (2242 * y + x).Prime :=
  ⟨1, 2241, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2243 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2243 ∧ (2243 * x + y).Prime ∧ (2243 * y + x).Prime :=
  ⟨3, 2240, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2244 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2244 ∧ (2244 * x + y).Prime ∧ (2244 * y + x).Prime :=
  ⟨35, 2209, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2245 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2245 ∧ (2245 * x + y).Prime ∧ (2245 * y + x).Prime :=
  ⟨16, 2229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2246 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2246 ∧ (2246 * x + y).Prime ∧ (2246 * y + x).Prime :=
  ⟨51, 2195, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2247 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2247 ∧ (2247 * x + y).Prime ∧ (2247 * y + x).Prime :=
  ⟨17, 2230, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2248 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2248 ∧ (2248 * x + y).Prime ∧ (2248 * y + x).Prime :=
  ⟨69, 2179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2249 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2249 ∧ (2249 * x + y).Prime ∧ (2249 * y + x).Prime :=
  ⟨6, 2243, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2250 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2250 ∧ (2250 * x + y).Prime ∧ (2250 * y + x).Prime :=
  ⟨97, 2153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2251 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2251 ∧ (2251 * x + y).Prime ∧ (2251 * y + x).Prime :=
  ⟨18, 2233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2252 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2252 ∧ (2252 * x + y).Prime ∧ (2252 * y + x).Prime :=
  ⟨21, 2231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2253 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2253 ∧ (2253 * x + y).Prime ∧ (2253 * y + x).Prime :=
  ⟨20, 2233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2254 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2254 ∧ (2254 * x + y).Prime ∧ (2254 * y + x).Prime :=
  ⟨59, 2195, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2255 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2255 ∧ (2255 * x + y).Prime ∧ (2255 * y + x).Prime :=
  ⟨8, 2247, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2256 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2256 ∧ (2256 * x + y).Prime ∧ (2256 * y + x).Prime :=
  ⟨29, 2227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2257 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2257 ∧ (2257 * x + y).Prime ∧ (2257 * y + x).Prime :=
  ⟨46, 2211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2258 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2258 ∧ (2258 * x + y).Prime ∧ (2258 * y + x).Prime :=
  ⟨209, 2049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2259 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2259 ∧ (2259 * x + y).Prime ∧ (2259 * y + x).Prime :=
  ⟨23, 2236, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2260 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2260 ∧ (2260 * x + y).Prime ∧ (2260 * y + x).Prime :=
  ⟨1, 2259, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2261 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2261 ∧ (2261 * x + y).Prime ∧ (2261 * y + x).Prime :=
  ⟨2, 2259, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2262 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2262 ∧ (2262 * x + y).Prime ∧ (2262 * y + x).Prime :=
  ⟨7, 2255, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2263 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2263 ∧ (2263 * x + y).Prime ∧ (2263 * y + x).Prime :=
  ⟨9, 2254, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2264 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2264 ∧ (2264 * x + y).Prime ∧ (2264 * y + x).Prime :=
  ⟨53, 2211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2265 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2265 ∧ (2265 * x + y).Prime ∧ (2265 * y + x).Prime :=
  ⟨14, 2251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2266 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2266 ∧ (2266 * x + y).Prime ∧ (2266 * y + x).Prime :=
  ⟨7, 2259, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2267 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2267 ∧ (2267 * x + y).Prime ∧ (2267 * y + x).Prime :=
  ⟨21, 2246, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2268 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2268 ∧ (2268 * x + y).Prime ∧ (2268 * y + x).Prime :=
  ⟨19, 2249, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2269 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2269 ∧ (2269 * x + y).Prime ∧ (2269 * y + x).Prime :=
  ⟨16, 2253, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2270 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2270 ∧ (2270 * x + y).Prime ∧ (2270 * y + x).Prime :=
  ⟨27, 2243, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2271 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2271 ∧ (2271 * x + y).Prime ∧ (2271 * y + x).Prime :=
  ⟨25, 2246, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2272 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2272 ∧ (2272 * x + y).Prime ∧ (2272 * y + x).Prime :=
  ⟨11, 2261, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2273 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2273 ∧ (2273 * x + y).Prime ∧ (2273 * y + x).Prime :=
  ⟨33, 2240, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2274 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2274 ∧ (2274 * x + y).Prime ∧ (2274 * y + x).Prime :=
  ⟨1, 2273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2275 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2275 ∧ (2275 * x + y).Prime ∧ (2275 * y + x).Prime :=
  ⟨9, 2266, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2276 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2276 ∧ (2276 * x + y).Prime ∧ (2276 * y + x).Prime :=
  ⟨9, 2267, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2277 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2277 ∧ (2277 * x + y).Prime ∧ (2277 * y + x).Prime :=
  ⟨16, 2261, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2278 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2278 ∧ (2278 * x + y).Prime ∧ (2278 * y + x).Prime :=
  ⟨3, 2275, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2279 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2279 ∧ (2279 * x + y).Prime ∧ (2279 * y + x).Prime :=
  ⟨5, 2274, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2280 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2280 ∧ (2280 * x + y).Prime ∧ (2280 * y + x).Prime :=
  ⟨7, 2273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2281 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2281 ∧ (2281 * x + y).Prime ∧ (2281 * y + x).Prime :=
  ⟨1, 2280, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2282 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2282 ∧ (2282 * x + y).Prime ∧ (2282 * y + x).Prime :=
  ⟨5, 2277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2283 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2283 ∧ (2283 * x + y).Prime ∧ (2283 * y + x).Prime :=
  ⟨35, 2248, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2284 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2284 ∧ (2284 * x + y).Prime ∧ (2284 * y + x).Prime :=
  ⟨55, 2229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2285 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2285 ∧ (2285 * x + y).Prime ∧ (2285 * y + x).Prime :=
  ⟨117, 2168, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2286 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2286 ∧ (2286 * x + y).Prime ∧ (2286 * y + x).Prime :=
  ⟨35, 2251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2287 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2287 ∧ (2287 * x + y).Prime ∧ (2287 * y + x).Prime :=
  ⟨7, 2280, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2288 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2288 ∧ (2288 * x + y).Prime ∧ (2288 * y + x).Prime :=
  ⟨29, 2259, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2289 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2289 ∧ (2289 * x + y).Prime ∧ (2289 * y + x).Prime :=
  ⟨5, 2284, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2290 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2290 ∧ (2290 * x + y).Prime ∧ (2290 * y + x).Prime :=
  ⟨67, 2223, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2291 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2291 ∧ (2291 * x + y).Prime ∧ (2291 * y + x).Prime :=
  ⟨9, 2282, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2292 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2292 ∧ (2292 * x + y).Prime ∧ (2292 * y + x).Prime :=
  ⟨7, 2285, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2293 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2293 ∧ (2293 * x + y).Prime ∧ (2293 * y + x).Prime :=
  ⟨19, 2274, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2294 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2294 ∧ (2294 * x + y).Prime ∧ (2294 * y + x).Prime :=
  ⟨51, 2243, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2295 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2295 ∧ (2295 * x + y).Prime ∧ (2295 * y + x).Prime :=
  ⟨2, 2293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2296 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2296 ∧ (2296 * x + y).Prime ∧ (2296 * y + x).Prime :=
  ⟨15, 2281, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2297 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2297 ∧ (2297 * x + y).Prime ∧ (2297 * y + x).Prime :=
  ⟨35, 2262, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2298 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2298 ∧ (2298 * x + y).Prime ∧ (2298 * y + x).Prime :=
  ⟨125, 2173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2299 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2299 ∧ (2299 * x + y).Prime ∧ (2299 * y + x).Prime :=
  ⟨6, 2293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2300 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2300 ∧ (2300 * x + y).Prime ∧ (2300 * y + x).Prime :=
  ⟨51, 2249, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2301 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2301 ∧ (2301 * x + y).Prime ∧ (2301 * y + x).Prime :=
  ⟨49, 2252, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2302 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2302 ∧ (2302 * x + y).Prime ∧ (2302 * y + x).Prime :=
  ⟨1, 2301, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2303 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2303 ∧ (2303 * x + y).Prime ∧ (2303 * y + x).Prime :=
  ⟨3, 2300, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2304 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2304 ∧ (2304 * x + y).Prime ∧ (2304 * y + x).Prime :=
  ⟨43, 2261, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2305 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2305 ∧ (2305 * x + y).Prime ∧ (2305 * y + x).Prime :=
  ⟨7, 2298, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2306 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2306 ∧ (2306 * x + y).Prime ∧ (2306 * y + x).Prime :=
  ⟨17, 2289, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2307 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2307 ∧ (2307 * x + y).Prime ∧ (2307 * y + x).Prime :=
  ⟨97, 2210, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2308 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2308 ∧ (2308 * x + y).Prime ∧ (2308 * y + x).Prime :=
  ⟨103, 2205, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2309 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2309 ∧ (2309 * x + y).Prime ∧ (2309 * y + x).Prime :=
  ⟨35, 2274, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2310 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2310 ∧ (2310 * x + y).Prime ∧ (2310 * y + x).Prime :=
  ⟨79, 2231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2311 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2311 ∧ (2311 * x + y).Prime ∧ (2311 * y + x).Prime :=
  ⟨3, 2308, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2312 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2312 ∧ (2312 * x + y).Prime ∧ (2312 * y + x).Prime :=
  ⟨27, 2285, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2313 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2313 ∧ (2313 * x + y).Prime ∧ (2313 * y + x).Prime :=
  ⟨5, 2308, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2314 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2314 ∧ (2314 * x + y).Prime ∧ (2314 * y + x).Prime :=
  ⟨25, 2289, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2315 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2315 ∧ (2315 * x + y).Prime ∧ (2315 * y + x).Prime :=
  ⟨3, 2312, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2316 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2316 ∧ (2316 * x + y).Prime ∧ (2316 * y + x).Prime :=
  ⟨7, 2309, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2317 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2317 ∧ (2317 * x + y).Prime ∧ (2317 * y + x).Prime :=
  ⟨15, 2302, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2318 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2318 ∧ (2318 * x + y).Prime ∧ (2318 * y + x).Prime :=
  ⟨5, 2313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2319 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2319 ∧ (2319 * x + y).Prime ∧ (2319 * y + x).Prime :=
  ⟨1, 2318, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2320 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2320 ∧ (2320 * x + y).Prime ∧ (2320 * y + x).Prime :=
  ⟨3, 2317, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2321 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2321 ∧ (2321 * x + y).Prime ∧ (2321 * y + x).Prime :=
  ⟨2, 2319, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2322 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2322 ∧ (2322 * x + y).Prime ∧ (2322 * y + x).Prime :=
  ⟨35, 2287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2323 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2323 ∧ (2323 * x + y).Prime ∧ (2323 * y + x).Prime :=
  ⟨18, 2305, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2324 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2324 ∧ (2324 * x + y).Prime ∧ (2324 * y + x).Prime :=
  ⟨39, 2285, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2325 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2325 ∧ (2325 * x + y).Prime ∧ (2325 * y + x).Prime :=
  ⟨1, 2324, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2326 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2326 ∧ (2326 * x + y).Prime ∧ (2326 * y + x).Prime :=
  ⟨15, 2311, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2327 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2327 ∧ (2327 * x + y).Prime ∧ (2327 * y + x).Prime :=
  ⟨20, 2307, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2328 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2328 ∧ (2328 * x + y).Prime ∧ (2328 * y + x).Prime :=
  ⟨13, 2315, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2329 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2329 ∧ (2329 * x + y).Prime ∧ (2329 * y + x).Prime :=
  ⟨10, 2319, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2330 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2330 ∧ (2330 * x + y).Prime ∧ (2330 * y + x).Prime :=
  ⟨9, 2321, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2331 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2331 ∧ (2331 * x + y).Prime ∧ (2331 * y + x).Prime :=
  ⟨2, 2329, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2332 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2332 ∧ (2332 * x + y).Prime ∧ (2332 * y + x).Prime :=
  ⟨17, 2315, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2333 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2333 ∧ (2333 * x + y).Prime ∧ (2333 * y + x).Prime :=
  ⟨48, 2285, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2334 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2334 ∧ (2334 * x + y).Prime ∧ (2334 * y + x).Prime :=
  ⟨5, 2329, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2335 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2335 ∧ (2335 * x + y).Prime ∧ (2335 * y + x).Prime :=
  ⟨16, 2319, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2336 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2336 ∧ (2336 * x + y).Prime ∧ (2336 * y + x).Prime :=
  ⟨5, 2331, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2337 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2337 ∧ (2337 * x + y).Prime ∧ (2337 * y + x).Prime :=
  ⟨25, 2312, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2338 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2338 ∧ (2338 * x + y).Prime ∧ (2338 * y + x).Prime :=
  ⟨13, 2325, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2339 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2339 ∧ (2339 * x + y).Prime ∧ (2339 * y + x).Prime :=
  ⟨15, 2324, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2340 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2340 ∧ (2340 * x + y).Prime ∧ (2340 * y + x).Prime :=
  ⟨1, 2339, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2341 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2341 ∧ (2341 * x + y).Prime ∧ (2341 * y + x).Prime :=
  ⟨11, 2330, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2342 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2342 ∧ (2342 * x + y).Prime ∧ (2342 * y + x).Prime :=
  ⟨21, 2321, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2343 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2343 ∧ (2343 * x + y).Prime ∧ (2343 * y + x).Prime :=
  ⟨34, 2309, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2344 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2344 ∧ (2344 * x + y).Prime ∧ (2344 * y + x).Prime :=
  ⟨35, 2309, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2345 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2345 ∧ (2345 * x + y).Prime ∧ (2345 * y + x).Prime :=
  ⟨17, 2328, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2346 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2346 ∧ (2346 * x + y).Prime ∧ (2346 * y + x).Prime :=
  ⟨1, 2345, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2347 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2347 ∧ (2347 * x + y).Prime ∧ (2347 * y + x).Prime :=
  ⟨15, 2332, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2348 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2348 ∧ (2348 * x + y).Prime ∧ (2348 * y + x).Prime :=
  ⟨195, 2153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2349 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2349 ∧ (2349 * x + y).Prime ∧ (2349 * y + x).Prime :=
  ⟨14, 2335, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2350 : ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = 2350 ∧ (2350 * x + y).Prime ∧ (2350 * y + x).Prime :=
  ⟨51, 2299, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_2201_2220 (n : ℕ) (hlo : 2201 ≤ n) (hhi : n ≤ 2220) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (n * x + y).Prime ∧ (n * y + x).Prime := by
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
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (n * x + y).Prime ∧ (n * y + x).Prime := by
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
private theorem exists_block_2241_2260 (n : ℕ) (hlo : 2241 ≤ n) (hhi : n ≤ 2260) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (n * x + y).Prime ∧ (n * y + x).Prime := by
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
  · exact exists_2251
  · exact exists_2252
  · exact exists_2253
  · exact exists_2254
  · exact exists_2255
  · exact exists_2256
  · exact exists_2257
  · exact exists_2258
  · exact exists_2259
  · exact exists_2260
private theorem exists_block_2261_2280 (n : ℕ) (hlo : 2261 ≤ n) (hhi : n ≤ 2280) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (n * x + y).Prime ∧ (n * y + x).Prime := by
  interval_cases n
  · exact exists_2261
  · exact exists_2262
  · exact exists_2263
  · exact exists_2264
  · exact exists_2265
  · exact exists_2266
  · exact exists_2267
  · exact exists_2268
  · exact exists_2269
  · exact exists_2270
  · exact exists_2271
  · exact exists_2272
  · exact exists_2273
  · exact exists_2274
  · exact exists_2275
  · exact exists_2276
  · exact exists_2277
  · exact exists_2278
  · exact exists_2279
  · exact exists_2280
private theorem exists_block_2281_2300 (n : ℕ) (hlo : 2281 ≤ n) (hhi : n ≤ 2300) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (n * x + y).Prime ∧ (n * y + x).Prime := by
  interval_cases n
  · exact exists_2281
  · exact exists_2282
  · exact exists_2283
  · exact exists_2284
  · exact exists_2285
  · exact exists_2286
  · exact exists_2287
  · exact exists_2288
  · exact exists_2289
  · exact exists_2290
  · exact exists_2291
  · exact exists_2292
  · exact exists_2293
  · exact exists_2294
  · exact exists_2295
  · exact exists_2296
  · exact exists_2297
  · exact exists_2298
  · exact exists_2299
  · exact exists_2300
private theorem exists_block_2301_2320 (n : ℕ) (hlo : 2301 ≤ n) (hhi : n ≤ 2320) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (n * x + y).Prime ∧ (n * y + x).Prime := by
  interval_cases n
  · exact exists_2301
  · exact exists_2302
  · exact exists_2303
  · exact exists_2304
  · exact exists_2305
  · exact exists_2306
  · exact exists_2307
  · exact exists_2308
  · exact exists_2309
  · exact exists_2310
  · exact exists_2311
  · exact exists_2312
  · exact exists_2313
  · exact exists_2314
  · exact exists_2315
  · exact exists_2316
  · exact exists_2317
  · exact exists_2318
  · exact exists_2319
  · exact exists_2320
private theorem exists_block_2321_2340 (n : ℕ) (hlo : 2321 ≤ n) (hhi : n ≤ 2340) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (n * x + y).Prime ∧ (n * y + x).Prime := by
  interval_cases n
  · exact exists_2321
  · exact exists_2322
  · exact exists_2323
  · exact exists_2324
  · exact exists_2325
  · exact exists_2326
  · exact exists_2327
  · exact exists_2328
  · exact exists_2329
  · exact exists_2330
  · exact exists_2331
  · exact exists_2332
  · exact exists_2333
  · exact exists_2334
  · exact exists_2335
  · exact exists_2336
  · exact exists_2337
  · exact exists_2338
  · exact exists_2339
  · exact exists_2340
private theorem exists_block_2341_2350 (n : ℕ) (hlo : 2341 ≤ n) (hhi : n ≤ 2350) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (n * x + y).Prime ∧ (n * y + x).Prime := by
  interval_cases n
  · exact exists_2341
  · exact exists_2342
  · exact exists_2343
  · exact exists_2344
  · exact exists_2345
  · exact exists_2346
  · exact exists_2347
  · exact exists_2348
  · exact exists_2349
  · exact exists_2350

private theorem exists_of_range (n : ℕ) (hn : 2200 < n) (hN : n ≤ 2350) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (n * x + y).Prime ∧ (n * y + x).Prime := by
  rcases Nat.lt_or_ge n 2221 with h2221 | h2221
  · exact exists_block_2201_2220 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h2221)
  rcases Nat.lt_or_ge n 2241 with h2241 | h2241
  · exact exists_block_2221_2240 n h2221 (Nat.lt_succ_iff.mp h2241)
  rcases Nat.lt_or_ge n 2261 with h2261 | h2261
  · exact exists_block_2241_2260 n h2241 (Nat.lt_succ_iff.mp h2261)
  rcases Nat.lt_or_ge n 2281 with h2281 | h2281
  · exact exists_block_2261_2280 n h2261 (Nat.lt_succ_iff.mp h2281)
  rcases Nat.lt_or_ge n 2301 with h2301 | h2301
  · exact exists_block_2281_2300 n h2281 (Nat.lt_succ_iff.mp h2301)
  rcases Nat.lt_or_ge n 2321 with h2321 | h2321
  · exact exists_block_2301_2320 n h2301 (Nat.lt_succ_iff.mp h2321)
  rcases Nat.lt_or_ge n 2341 with h2341 | h2341
  · exact exists_block_2321_2340 n h2321 (Nat.lt_succ_iff.mp h2341)
  exact exists_block_2341_2350 n h2341 hN

def H1 : Prop :=
  ∀ n : ℕ, 2200 < n → n ≤ 2350 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (n * x + y).Prime ∧ (n * y + x).Prime

def H2 : Prop :=
  ∀ n : ℕ, 2350 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (n * x + y).Prime ∧ (n * y + x).Prime

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_OeisA232194_conjecture_3_R1_H2_R1.H4 := by
  intro h1 h2 n hl
  rcases Nat.lt_or_ge 2350 n with h | h
  · exact h2 n h
  · exact h1 n hl h

end OMA.R_OeisA232194_conjecture_3_R1_H2_R1_H4_R1
