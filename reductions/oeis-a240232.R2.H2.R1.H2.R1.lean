import OMAReductions.R_oeis_a240232_R2_H2_R1
import Mathlib

/-
  Every p with 2150 < p ≤ 2300 satisfies the leftover claim of oeis-a240232.R2.H2.R1, by explicit witnesses.
  The witnesses come from the same search used for the parent split (2000 < p ≤ 2150).
  The leftover is every p > 2300.
-/

namespace OMA.R_oeis_a240232_R2_H2_R1_H2_R1

private theorem exists_2151 (hp : Nat.Prime 2151) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2151 + a) ∧ Nat.Prime (2151 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2152 (hp : Nat.Prime 2152) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2152 + a) ∧ Nat.Prime (2152 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2153 (hp : Nat.Prime 2153) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2153 + a) ∧ Nat.Prime (2153 + a ^ 2) :=
  ⟨84, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2154 (hp : Nat.Prime 2154) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2154 + a) ∧ Nat.Prime (2154 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2155 (hp : Nat.Prime 2155) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2155 + a) ∧ Nat.Prime (2155 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2156 (hp : Nat.Prime 2156) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2156 + a) ∧ Nat.Prime (2156 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2157 (hp : Nat.Prime 2157) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2157 + a) ∧ Nat.Prime (2157 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2158 (hp : Nat.Prime 2158) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2158 + a) ∧ Nat.Prime (2158 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2159 (hp : Nat.Prime 2159) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2159 + a) ∧ Nat.Prime (2159 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2160 (hp : Nat.Prime 2160) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2160 + a) ∧ Nat.Prime (2160 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2161 (hp : Nat.Prime 2161) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2161 + a) ∧ Nat.Prime (2161 + a ^ 2) :=
  ⟨76, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2162 (hp : Nat.Prime 2162) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2162 + a) ∧ Nat.Prime (2162 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2163 (hp : Nat.Prime 2163) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2163 + a) ∧ Nat.Prime (2163 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2164 (hp : Nat.Prime 2164) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2164 + a) ∧ Nat.Prime (2164 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2165 (hp : Nat.Prime 2165) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2165 + a) ∧ Nat.Prime (2165 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2166 (hp : Nat.Prime 2166) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2166 + a) ∧ Nat.Prime (2166 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2167 (hp : Nat.Prime 2167) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2167 + a) ∧ Nat.Prime (2167 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2168 (hp : Nat.Prime 2168) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2168 + a) ∧ Nat.Prime (2168 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2169 (hp : Nat.Prime 2169) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2169 + a) ∧ Nat.Prime (2169 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2170 (hp : Nat.Prime 2170) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2170 + a) ∧ Nat.Prime (2170 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2171 (hp : Nat.Prime 2171) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2171 + a) ∧ Nat.Prime (2171 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2172 (hp : Nat.Prime 2172) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2172 + a) ∧ Nat.Prime (2172 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2173 (hp : Nat.Prime 2173) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2173 + a) ∧ Nat.Prime (2173 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2174 (hp : Nat.Prime 2174) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2174 + a) ∧ Nat.Prime (2174 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2175 (hp : Nat.Prime 2175) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2175 + a) ∧ Nat.Prime (2175 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2176 (hp : Nat.Prime 2176) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2176 + a) ∧ Nat.Prime (2176 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2177 (hp : Nat.Prime 2177) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2177 + a) ∧ Nat.Prime (2177 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2178 (hp : Nat.Prime 2178) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2178 + a) ∧ Nat.Prime (2178 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2179 (hp : Nat.Prime 2179) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2179 + a) ∧ Nat.Prime (2179 + a ^ 2) :=
  ⟨28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2180 (hp : Nat.Prime 2180) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2180 + a) ∧ Nat.Prime (2180 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2181 (hp : Nat.Prime 2181) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2181 + a) ∧ Nat.Prime (2181 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2182 (hp : Nat.Prime 2182) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2182 + a) ∧ Nat.Prime (2182 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2183 (hp : Nat.Prime 2183) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2183 + a) ∧ Nat.Prime (2183 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2184 (hp : Nat.Prime 2184) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2184 + a) ∧ Nat.Prime (2184 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2185 (hp : Nat.Prime 2185) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2185 + a) ∧ Nat.Prime (2185 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2186 (hp : Nat.Prime 2186) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2186 + a) ∧ Nat.Prime (2186 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2187 (hp : Nat.Prime 2187) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2187 + a) ∧ Nat.Prime (2187 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2188 (hp : Nat.Prime 2188) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2188 + a) ∧ Nat.Prime (2188 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2189 (hp : Nat.Prime 2189) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2189 + a) ∧ Nat.Prime (2189 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2190 (hp : Nat.Prime 2190) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2190 + a) ∧ Nat.Prime (2190 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2191 (hp : Nat.Prime 2191) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2191 + a) ∧ Nat.Prime (2191 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2192 (hp : Nat.Prime 2192) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2192 + a) ∧ Nat.Prime (2192 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2193 (hp : Nat.Prime 2193) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2193 + a) ∧ Nat.Prime (2193 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2194 (hp : Nat.Prime 2194) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2194 + a) ∧ Nat.Prime (2194 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2195 (hp : Nat.Prime 2195) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2195 + a) ∧ Nat.Prime (2195 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2196 (hp : Nat.Prime 2196) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2196 + a) ∧ Nat.Prime (2196 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2197 (hp : Nat.Prime 2197) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2197 + a) ∧ Nat.Prime (2197 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2198 (hp : Nat.Prime 2198) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2198 + a) ∧ Nat.Prime (2198 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2199 (hp : Nat.Prime 2199) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2199 + a) ∧ Nat.Prime (2199 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2200 (hp : Nat.Prime 2200) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2200 + a) ∧ Nat.Prime (2200 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2201 (hp : Nat.Prime 2201) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2201 + a) ∧ Nat.Prime (2201 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2202 (hp : Nat.Prime 2202) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2202 + a) ∧ Nat.Prime (2202 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2203 (hp : Nat.Prime 2203) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2203 + a) ∧ Nat.Prime (2203 + a ^ 2) :=
  ⟨34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2204 (hp : Nat.Prime 2204) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2204 + a) ∧ Nat.Prime (2204 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2205 (hp : Nat.Prime 2205) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2205 + a) ∧ Nat.Prime (2205 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2206 (hp : Nat.Prime 2206) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2206 + a) ∧ Nat.Prime (2206 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2207 (hp : Nat.Prime 2207) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2207 + a) ∧ Nat.Prime (2207 + a ^ 2) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2208 (hp : Nat.Prime 2208) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2208 + a) ∧ Nat.Prime (2208 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2209 (hp : Nat.Prime 2209) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2209 + a) ∧ Nat.Prime (2209 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2210 (hp : Nat.Prime 2210) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2210 + a) ∧ Nat.Prime (2210 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2211 (hp : Nat.Prime 2211) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2211 + a) ∧ Nat.Prime (2211 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2212 (hp : Nat.Prime 2212) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2212 + a) ∧ Nat.Prime (2212 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2213 (hp : Nat.Prime 2213) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2213 + a) ∧ Nat.Prime (2213 + a ^ 2) :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2214 (hp : Nat.Prime 2214) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2214 + a) ∧ Nat.Prime (2214 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2215 (hp : Nat.Prime 2215) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2215 + a) ∧ Nat.Prime (2215 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2216 (hp : Nat.Prime 2216) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2216 + a) ∧ Nat.Prime (2216 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2217 (hp : Nat.Prime 2217) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2217 + a) ∧ Nat.Prime (2217 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2218 (hp : Nat.Prime 2218) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2218 + a) ∧ Nat.Prime (2218 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2219 (hp : Nat.Prime 2219) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2219 + a) ∧ Nat.Prime (2219 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2220 (hp : Nat.Prime 2220) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2220 + a) ∧ Nat.Prime (2220 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2221 (hp : Nat.Prime 2221) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2221 + a) ∧ Nat.Prime (2221 + a ^ 2) :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2222 (hp : Nat.Prime 2222) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2222 + a) ∧ Nat.Prime (2222 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2223 (hp : Nat.Prime 2223) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2223 + a) ∧ Nat.Prime (2223 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2224 (hp : Nat.Prime 2224) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2224 + a) ∧ Nat.Prime (2224 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2225 (hp : Nat.Prime 2225) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2225 + a) ∧ Nat.Prime (2225 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2226 (hp : Nat.Prime 2226) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2226 + a) ∧ Nat.Prime (2226 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2227 (hp : Nat.Prime 2227) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2227 + a) ∧ Nat.Prime (2227 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2228 (hp : Nat.Prime 2228) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2228 + a) ∧ Nat.Prime (2228 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2229 (hp : Nat.Prime 2229) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2229 + a) ∧ Nat.Prime (2229 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2230 (hp : Nat.Prime 2230) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2230 + a) ∧ Nat.Prime (2230 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2231 (hp : Nat.Prime 2231) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2231 + a) ∧ Nat.Prime (2231 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2232 (hp : Nat.Prime 2232) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2232 + a) ∧ Nat.Prime (2232 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2233 (hp : Nat.Prime 2233) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2233 + a) ∧ Nat.Prime (2233 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2234 (hp : Nat.Prime 2234) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2234 + a) ∧ Nat.Prime (2234 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2235 (hp : Nat.Prime 2235) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2235 + a) ∧ Nat.Prime (2235 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2236 (hp : Nat.Prime 2236) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2236 + a) ∧ Nat.Prime (2236 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2237 (hp : Nat.Prime 2237) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2237 + a) ∧ Nat.Prime (2237 + a ^ 2) :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2238 (hp : Nat.Prime 2238) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2238 + a) ∧ Nat.Prime (2238 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2239 (hp : Nat.Prime 2239) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2239 + a) ∧ Nat.Prime (2239 + a ^ 2) :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2240 (hp : Nat.Prime 2240) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2240 + a) ∧ Nat.Prime (2240 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2241 (hp : Nat.Prime 2241) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2241 + a) ∧ Nat.Prime (2241 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2242 (hp : Nat.Prime 2242) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2242 + a) ∧ Nat.Prime (2242 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2243 (hp : Nat.Prime 2243) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2243 + a) ∧ Nat.Prime (2243 + a ^ 2) :=
  ⟨24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2244 (hp : Nat.Prime 2244) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2244 + a) ∧ Nat.Prime (2244 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2245 (hp : Nat.Prime 2245) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2245 + a) ∧ Nat.Prime (2245 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2246 (hp : Nat.Prime 2246) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2246 + a) ∧ Nat.Prime (2246 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2247 (hp : Nat.Prime 2247) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2247 + a) ∧ Nat.Prime (2247 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2248 (hp : Nat.Prime 2248) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2248 + a) ∧ Nat.Prime (2248 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2249 (hp : Nat.Prime 2249) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2249 + a) ∧ Nat.Prime (2249 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2250 (hp : Nat.Prime 2250) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2250 + a) ∧ Nat.Prime (2250 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2251 (hp : Nat.Prime 2251) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2251 + a) ∧ Nat.Prime (2251 + a ^ 2) :=
  ⟨36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2252 (hp : Nat.Prime 2252) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2252 + a) ∧ Nat.Prime (2252 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2253 (hp : Nat.Prime 2253) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2253 + a) ∧ Nat.Prime (2253 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2254 (hp : Nat.Prime 2254) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2254 + a) ∧ Nat.Prime (2254 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2255 (hp : Nat.Prime 2255) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2255 + a) ∧ Nat.Prime (2255 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2256 (hp : Nat.Prime 2256) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2256 + a) ∧ Nat.Prime (2256 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2257 (hp : Nat.Prime 2257) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2257 + a) ∧ Nat.Prime (2257 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2258 (hp : Nat.Prime 2258) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2258 + a) ∧ Nat.Prime (2258 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2259 (hp : Nat.Prime 2259) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2259 + a) ∧ Nat.Prime (2259 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2260 (hp : Nat.Prime 2260) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2260 + a) ∧ Nat.Prime (2260 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2261 (hp : Nat.Prime 2261) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2261 + a) ∧ Nat.Prime (2261 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2262 (hp : Nat.Prime 2262) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2262 + a) ∧ Nat.Prime (2262 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2263 (hp : Nat.Prime 2263) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2263 + a) ∧ Nat.Prime (2263 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2264 (hp : Nat.Prime 2264) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2264 + a) ∧ Nat.Prime (2264 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2265 (hp : Nat.Prime 2265) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2265 + a) ∧ Nat.Prime (2265 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2266 (hp : Nat.Prime 2266) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2266 + a) ∧ Nat.Prime (2266 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2267 (hp : Nat.Prime 2267) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2267 + a) ∧ Nat.Prime (2267 + a ^ 2) :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2268 (hp : Nat.Prime 2268) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2268 + a) ∧ Nat.Prime (2268 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2269 (hp : Nat.Prime 2269) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2269 + a) ∧ Nat.Prime (2269 + a ^ 2) :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2270 (hp : Nat.Prime 2270) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2270 + a) ∧ Nat.Prime (2270 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2271 (hp : Nat.Prime 2271) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2271 + a) ∧ Nat.Prime (2271 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2272 (hp : Nat.Prime 2272) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2272 + a) ∧ Nat.Prime (2272 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2273 (hp : Nat.Prime 2273) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2273 + a) ∧ Nat.Prime (2273 + a ^ 2) :=
  ⟨120, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2274 (hp : Nat.Prime 2274) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2274 + a) ∧ Nat.Prime (2274 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2275 (hp : Nat.Prime 2275) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2275 + a) ∧ Nat.Prime (2275 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2276 (hp : Nat.Prime 2276) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2276 + a) ∧ Nat.Prime (2276 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2277 (hp : Nat.Prime 2277) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2277 + a) ∧ Nat.Prime (2277 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2278 (hp : Nat.Prime 2278) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2278 + a) ∧ Nat.Prime (2278 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2279 (hp : Nat.Prime 2279) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2279 + a) ∧ Nat.Prime (2279 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2280 (hp : Nat.Prime 2280) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2280 + a) ∧ Nat.Prime (2280 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2281 (hp : Nat.Prime 2281) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2281 + a) ∧ Nat.Prime (2281 + a ^ 2) :=
  ⟨30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2282 (hp : Nat.Prime 2282) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2282 + a) ∧ Nat.Prime (2282 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2283 (hp : Nat.Prime 2283) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2283 + a) ∧ Nat.Prime (2283 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2284 (hp : Nat.Prime 2284) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2284 + a) ∧ Nat.Prime (2284 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2285 (hp : Nat.Prime 2285) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2285 + a) ∧ Nat.Prime (2285 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2286 (hp : Nat.Prime 2286) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2286 + a) ∧ Nat.Prime (2286 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2287 (hp : Nat.Prime 2287) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2287 + a) ∧ Nat.Prime (2287 + a ^ 2) :=
  ⟨70, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2288 (hp : Nat.Prime 2288) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2288 + a) ∧ Nat.Prime (2288 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2289 (hp : Nat.Prime 2289) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2289 + a) ∧ Nat.Prime (2289 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2290 (hp : Nat.Prime 2290) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2290 + a) ∧ Nat.Prime (2290 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2291 (hp : Nat.Prime 2291) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2291 + a) ∧ Nat.Prime (2291 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2292 (hp : Nat.Prime 2292) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2292 + a) ∧ Nat.Prime (2292 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2293 (hp : Nat.Prime 2293) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2293 + a) ∧ Nat.Prime (2293 + a ^ 2) :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2294 (hp : Nat.Prime 2294) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2294 + a) ∧ Nat.Prime (2294 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2295 (hp : Nat.Prime 2295) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2295 + a) ∧ Nat.Prime (2295 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2296 (hp : Nat.Prime 2296) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2296 + a) ∧ Nat.Prime (2296 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2297 (hp : Nat.Prime 2297) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2297 + a) ∧ Nat.Prime (2297 + a ^ 2) :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2298 (hp : Nat.Prime 2298) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2298 + a) ∧ Nat.Prime (2298 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2299 (hp : Nat.Prime 2299) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2299 + a) ∧ Nat.Prime (2299 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_2300 (hp : Nat.Prime 2300) : ∃ a : ℕ, 0 < a ∧ Nat.Prime (2300 + a) ∧ Nat.Prime (2300 + a ^ 2) :=
  absurd hp (by norm_num)
private theorem exists_block_2151_2170 (p : ℕ) (hlo : 2151 ≤ p) (hhi : p ≤ 2170) (hp : Nat.Prime p) :
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  interval_cases p
  · exact exists_2151 hp
  · exact exists_2152 hp
  · exact exists_2153 hp
  · exact exists_2154 hp
  · exact exists_2155 hp
  · exact exists_2156 hp
  · exact exists_2157 hp
  · exact exists_2158 hp
  · exact exists_2159 hp
  · exact exists_2160 hp
  · exact exists_2161 hp
  · exact exists_2162 hp
  · exact exists_2163 hp
  · exact exists_2164 hp
  · exact exists_2165 hp
  · exact exists_2166 hp
  · exact exists_2167 hp
  · exact exists_2168 hp
  · exact exists_2169 hp
  · exact exists_2170 hp
private theorem exists_block_2171_2190 (p : ℕ) (hlo : 2171 ≤ p) (hhi : p ≤ 2190) (hp : Nat.Prime p) :
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  interval_cases p
  · exact exists_2171 hp
  · exact exists_2172 hp
  · exact exists_2173 hp
  · exact exists_2174 hp
  · exact exists_2175 hp
  · exact exists_2176 hp
  · exact exists_2177 hp
  · exact exists_2178 hp
  · exact exists_2179 hp
  · exact exists_2180 hp
  · exact exists_2181 hp
  · exact exists_2182 hp
  · exact exists_2183 hp
  · exact exists_2184 hp
  · exact exists_2185 hp
  · exact exists_2186 hp
  · exact exists_2187 hp
  · exact exists_2188 hp
  · exact exists_2189 hp
  · exact exists_2190 hp
private theorem exists_block_2191_2210 (p : ℕ) (hlo : 2191 ≤ p) (hhi : p ≤ 2210) (hp : Nat.Prime p) :
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  interval_cases p
  · exact exists_2191 hp
  · exact exists_2192 hp
  · exact exists_2193 hp
  · exact exists_2194 hp
  · exact exists_2195 hp
  · exact exists_2196 hp
  · exact exists_2197 hp
  · exact exists_2198 hp
  · exact exists_2199 hp
  · exact exists_2200 hp
  · exact exists_2201 hp
  · exact exists_2202 hp
  · exact exists_2203 hp
  · exact exists_2204 hp
  · exact exists_2205 hp
  · exact exists_2206 hp
  · exact exists_2207 hp
  · exact exists_2208 hp
  · exact exists_2209 hp
  · exact exists_2210 hp
private theorem exists_block_2211_2230 (p : ℕ) (hlo : 2211 ≤ p) (hhi : p ≤ 2230) (hp : Nat.Prime p) :
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  interval_cases p
  · exact exists_2211 hp
  · exact exists_2212 hp
  · exact exists_2213 hp
  · exact exists_2214 hp
  · exact exists_2215 hp
  · exact exists_2216 hp
  · exact exists_2217 hp
  · exact exists_2218 hp
  · exact exists_2219 hp
  · exact exists_2220 hp
  · exact exists_2221 hp
  · exact exists_2222 hp
  · exact exists_2223 hp
  · exact exists_2224 hp
  · exact exists_2225 hp
  · exact exists_2226 hp
  · exact exists_2227 hp
  · exact exists_2228 hp
  · exact exists_2229 hp
  · exact exists_2230 hp
private theorem exists_block_2231_2250 (p : ℕ) (hlo : 2231 ≤ p) (hhi : p ≤ 2250) (hp : Nat.Prime p) :
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  interval_cases p
  · exact exists_2231 hp
  · exact exists_2232 hp
  · exact exists_2233 hp
  · exact exists_2234 hp
  · exact exists_2235 hp
  · exact exists_2236 hp
  · exact exists_2237 hp
  · exact exists_2238 hp
  · exact exists_2239 hp
  · exact exists_2240 hp
  · exact exists_2241 hp
  · exact exists_2242 hp
  · exact exists_2243 hp
  · exact exists_2244 hp
  · exact exists_2245 hp
  · exact exists_2246 hp
  · exact exists_2247 hp
  · exact exists_2248 hp
  · exact exists_2249 hp
  · exact exists_2250 hp
private theorem exists_block_2251_2270 (p : ℕ) (hlo : 2251 ≤ p) (hhi : p ≤ 2270) (hp : Nat.Prime p) :
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  interval_cases p
  · exact exists_2251 hp
  · exact exists_2252 hp
  · exact exists_2253 hp
  · exact exists_2254 hp
  · exact exists_2255 hp
  · exact exists_2256 hp
  · exact exists_2257 hp
  · exact exists_2258 hp
  · exact exists_2259 hp
  · exact exists_2260 hp
  · exact exists_2261 hp
  · exact exists_2262 hp
  · exact exists_2263 hp
  · exact exists_2264 hp
  · exact exists_2265 hp
  · exact exists_2266 hp
  · exact exists_2267 hp
  · exact exists_2268 hp
  · exact exists_2269 hp
  · exact exists_2270 hp
private theorem exists_block_2271_2290 (p : ℕ) (hlo : 2271 ≤ p) (hhi : p ≤ 2290) (hp : Nat.Prime p) :
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  interval_cases p
  · exact exists_2271 hp
  · exact exists_2272 hp
  · exact exists_2273 hp
  · exact exists_2274 hp
  · exact exists_2275 hp
  · exact exists_2276 hp
  · exact exists_2277 hp
  · exact exists_2278 hp
  · exact exists_2279 hp
  · exact exists_2280 hp
  · exact exists_2281 hp
  · exact exists_2282 hp
  · exact exists_2283 hp
  · exact exists_2284 hp
  · exact exists_2285 hp
  · exact exists_2286 hp
  · exact exists_2287 hp
  · exact exists_2288 hp
  · exact exists_2289 hp
  · exact exists_2290 hp
private theorem exists_block_2291_2300 (p : ℕ) (hlo : 2291 ≤ p) (hhi : p ≤ 2300) (hp : Nat.Prime p) :
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  interval_cases p
  · exact exists_2291 hp
  · exact exists_2292 hp
  · exact exists_2293 hp
  · exact exists_2294 hp
  · exact exists_2295 hp
  · exact exists_2296 hp
  · exact exists_2297 hp
  · exact exists_2298 hp
  · exact exists_2299 hp
  · exact exists_2300 hp

private theorem exists_of_range (p : ℕ) (hn : 2150 < p) (hN : p ≤ 2300) (hp : Nat.Prime p) :
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  rcases Nat.lt_or_ge p 2171 with h2171 | h2171
  · exact exists_block_2151_2170 p (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h2171) hp
  rcases Nat.lt_or_ge p 2191 with h2191 | h2191
  · exact exists_block_2171_2190 p h2171 (Nat.lt_succ_iff.mp h2191) hp
  rcases Nat.lt_or_ge p 2211 with h2211 | h2211
  · exact exists_block_2191_2210 p h2191 (Nat.lt_succ_iff.mp h2211) hp
  rcases Nat.lt_or_ge p 2231 with h2231 | h2231
  · exact exists_block_2211_2230 p h2211 (Nat.lt_succ_iff.mp h2231) hp
  rcases Nat.lt_or_ge p 2251 with h2251 | h2251
  · exact exists_block_2231_2250 p h2231 (Nat.lt_succ_iff.mp h2251) hp
  rcases Nat.lt_or_ge p 2271 with h2271 | h2271
  · exact exists_block_2251_2270 p h2251 (Nat.lt_succ_iff.mp h2271) hp
  rcases Nat.lt_or_ge p 2291 with h2291 | h2291
  · exact exists_block_2271_2290 p h2271 (Nat.lt_succ_iff.mp h2291) hp
  exact exists_block_2291_2300 p h2291 hN hp

def H1 : Prop :=
  ∀ p : ℕ, 2150 < p → p ≤ 2300 → Nat.Prime p → ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2)

def H2 : Prop :=
  ∀ p : ℕ, 2300 < p → Nat.Prime p → ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2)

theorem H1_holds : H1 := by
  intro p hn hN hp
  exact exists_of_range p hn hN hp

theorem main : H1 → H2 → OMA.R_oeis_a240232_R2_H2_R1.H2 := by
  intro h1 h2 p hl hp
  rcases Nat.lt_or_ge 2300 p with h | h
  · exact h2 p h hp
  · exact h1 p hl h hp

end OMA.R_oeis_a240232_R2_H2_R1_H2_R1
