import OMAReductions.R_oeis_a264025_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a264025.R1.H2.R1.H2.R1 at n = 2300 (cases in [2151, 2300]). -/

namespace OMA.R_oeis_a264025_R1_H2_R1_H2_R1_H2_R1

private theorem exists_2151 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2151 ∧ u % 4 = 1 ∧ 8 * (2151 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 5, 131, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2152 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2152 ∧ u % 4 = 1 ∧ 8 * (2152 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 73, 109, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2153 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2153 ∧ u % 4 = 1 ∧ 8 * (2153 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 33, 127, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2154 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2154 ∧ u % 4 = 1 ∧ 8 * (2154 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 73, 109, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2155 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2155 ∧ u % 4 = 1 ∧ 8 * (2155 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 33, 127, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2156 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2156 ∧ u % 4 = 1 ∧ 8 * (2156 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 9, 131, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2157 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2157 ∧ u % 4 = 1 ∧ 8 * (2157 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 73, 109, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2158 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2158 ∧ u % 4 = 1 ∧ 8 * (2158 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 113, 67, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2159 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2159 ∧ u % 4 = 1 ∧ 8 * (2159 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 25, 129, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2160 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2160 ∧ u % 4 = 1 ∧ 8 * (2160 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 113, 67, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2161 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2161 ∧ u % 4 = 1 ∧ 8 * (2161 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 25, 129, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2162 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2162 ∧ u % 4 = 1 ∧ 8 * (2162 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨4, 33, 127, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2163 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2163 ∧ u % 4 = 1 ∧ 8 * (2163 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 93, 93, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2164 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2164 ∧ u % 4 = 1 ∧ 8 * (2164 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 41, 125, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2165 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2165 ∧ u % 4 = 1 ∧ 8 * (2165 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 93, 93, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2166 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2166 ∧ u % 4 = 1 ∧ 8 * (2166 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 41, 125, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2167 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2167 ∧ u % 4 = 1 ∧ 8 * (2167 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 13, 131, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2168 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2168 ∧ u % 4 = 1 ∧ 8 * (2168 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 93, 93, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2169 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2169 ∧ u % 4 = 1 ∧ 8 * (2169 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 13, 131, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2170 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2170 ∧ u % 4 = 1 ∧ 8 * (2170 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨5, 9, 131, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2171 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2171 ∧ u % 4 = 1 ∧ 8 * (2171 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨7, 125, 39, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2172 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2172 ∧ u % 4 = 1 ∧ 8 * (2172 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 129, 27, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2173 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2173 ∧ u % 4 = 1 ∧ 8 * (2173 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 77, 107, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2174 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2174 ∧ u % 4 = 1 ∧ 8 * (2174 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 129, 27, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2175 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2175 ∧ u % 4 = 1 ∧ 8 * (2175 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 77, 107, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2176 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2176 ∧ u % 4 = 1 ∧ 8 * (2176 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨4, 13, 131, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2177 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2177 ∧ u % 4 = 1 ∧ 8 * (2177 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 57, 119, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2178 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2178 ∧ u % 4 = 1 ∧ 8 * (2178 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 77, 107, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2179 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2179 ∧ u % 4 = 1 ∧ 8 * (2179 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 85, 101, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2180 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2180 ∧ u % 4 = 1 ∧ 8 * (2180 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨7, 33, 127, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2181 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2181 ∧ u % 4 = 1 ∧ 8 * (2181 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 85, 101, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2182 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2182 ∧ u % 4 = 1 ∧ 8 * (2182 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 17, 131, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2183 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2183 ∧ u % 4 = 1 ∧ 8 * (2183 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨6, 93, 93, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2184 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2184 ∧ u % 4 = 1 ∧ 8 * (2184 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 17, 131, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2185 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2185 ∧ u % 4 = 1 ∧ 8 * (2185 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 125, 43, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2186 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2186 ∧ u % 4 = 1 ∧ 8 * (2186 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 29, 129, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2187 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2187 ∧ u % 4 = 1 ∧ 8 * (2187 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 125, 43, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2188 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2188 ∧ u % 4 = 1 ∧ 8 * (2188 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 37, 127, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2189 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2189 ∧ u % 4 = 1 ∧ 8 * (2189 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 109, 75, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2190 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2190 ∧ u % 4 = 1 ∧ 8 * (2190 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 37, 127, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2191 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2191 ∧ u % 4 = 1 ∧ 8 * (2191 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 109, 75, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2192 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2192 ∧ u % 4 = 1 ∧ 8 * (2192 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 49, 123, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2193 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2193 ∧ u % 4 = 1 ∧ 8 * (2193 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 37, 127, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2194 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2194 ∧ u % 4 = 1 ∧ 8 * (2194 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 49, 123, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2195 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2195 ∧ u % 4 = 1 ∧ 8 * (2195 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨4, 29, 129, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2196 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2196 ∧ u % 4 = 1 ∧ 8 * (2196 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨5, 17, 131, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2197 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2197 ∧ u % 4 = 1 ∧ 8 * (2197 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 49, 123, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2198 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2198 ∧ u % 4 = 1 ∧ 8 * (2198 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨4, 109, 75, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2199 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2199 ∧ u % 4 = 1 ∧ 8 * (2199 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 81, 105, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2200 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2200 ∧ u % 4 = 1 ∧ 8 * (2200 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨5, 29, 129, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2201 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2201 ∧ u % 4 = 1 ∧ 8 * (2201 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 21, 131, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2202 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2202 ∧ u % 4 = 1 ∧ 8 * (2202 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨5, 37, 127, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2203 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2203 ∧ u % 4 = 1 ∧ 8 * (2203 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 21, 131, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2204 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2204 ∧ u % 4 = 1 ∧ 8 * (2204 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 81, 105, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2205 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2205 ∧ u % 4 = 1 ∧ 8 * (2205 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨6, 125, 43, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2206 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2206 ∧ u % 4 = 1 ∧ 8 * (2206 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 21, 131, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2207 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2207 ∧ u % 4 = 1 ∧ 8 * (2207 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 45, 125, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2208 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2208 ∧ u % 4 = 1 ∧ 8 * (2208 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 117, 63, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2209 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2209 ∧ u % 4 = 1 ∧ 8 * (2209 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 121, 55, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2210 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2210 ∧ u % 4 = 1 ∧ 8 * (2210 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 93, 95, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2211 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2211 ∧ u % 4 = 1 ∧ 8 * (2211 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 121, 55, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2212 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2212 ∧ u % 4 = 1 ∧ 8 * (2212 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 1, 133, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2213 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2213 ∧ u % 4 = 1 ∧ 8 * (2213 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 133, 3, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2214 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2214 ∧ u % 4 = 1 ∧ 8 * (2214 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 1, 133, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2215 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2215 ∧ u % 4 = 1 ∧ 8 * (2215 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 5, 133, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2216 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2216 ∧ u % 4 = 1 ∧ 8 * (2216 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 89, 99, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2217 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2217 ∧ u % 4 = 1 ∧ 8 * (2217 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 33, 129, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2218 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2218 ∧ u % 4 = 1 ∧ 8 * (2218 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 133, 7, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2219 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2219 ∧ u % 4 = 1 ∧ 8 * (2219 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 33, 129, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2220 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2220 ∧ u % 4 = 1 ∧ 8 * (2220 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 133, 7, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2221 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2221 ∧ u % 4 = 1 ∧ 8 * (2221 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 89, 99, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2222 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2222 ∧ u % 4 = 1 ∧ 8 * (2222 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 9, 133, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2223 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2223 ∧ u % 4 = 1 ∧ 8 * (2223 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 133, 7, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2224 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2224 ∧ u % 4 = 1 ∧ 8 * (2224 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 25, 131, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2225 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2225 ∧ u % 4 = 1 ∧ 8 * (2225 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨4, 89, 99, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2226 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2226 ∧ u % 4 = 1 ∧ 8 * (2226 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 25, 131, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2227 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2227 ∧ u % 4 = 1 ∧ 8 * (2227 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 41, 127, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2228 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2228 ∧ u % 4 = 1 ∧ 8 * (2228 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨6, 117, 63, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2229 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2229 ∧ u % 4 = 1 ∧ 8 * (2229 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 41, 127, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2230 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2230 ∧ u % 4 = 1 ∧ 8 * (2230 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 85, 103, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2231 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2231 ∧ u % 4 = 1 ∧ 8 * (2231 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨4, 9, 133, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2232 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2232 ∧ u % 4 = 1 ∧ 8 * (2232 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 85, 103, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2233 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2233 ∧ u % 4 = 1 ∧ 8 * (2233 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 13, 133, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2234 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2234 ∧ u % 4 = 1 ∧ 8 * (2234 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 129, 35, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2235 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2235 ∧ u % 4 = 1 ∧ 8 * (2235 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 13, 133, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2236 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2236 ∧ u % 4 = 1 ∧ 8 * (2236 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 61, 119, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2237 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2237 ∧ u % 4 = 1 ∧ 8 * (2237 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 57, 121, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2238 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2238 ∧ u % 4 = 1 ∧ 8 * (2238 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 61, 119, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2239 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2239 ∧ u % 4 = 1 ∧ 8 * (2239 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 57, 121, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2240 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2240 ∧ u % 4 = 1 ∧ 8 * (2240 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 65, 117, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2241 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2241 ∧ u % 4 = 1 ∧ 8 * (2241 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 61, 119, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2242 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2242 ∧ u % 4 = 1 ∧ 8 * (2242 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 65, 117, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2243 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2243 ∧ u % 4 = 1 ∧ 8 * (2243 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 53, 123, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2244 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2244 ∧ u % 4 = 1 ∧ 8 * (2244 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨5, 85, 103, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2245 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2245 ∧ u % 4 = 1 ∧ 8 * (2245 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 53, 123, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2246 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2246 ∧ u % 4 = 1 ∧ 8 * (2246 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨4, 57, 121, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2247 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2247 ∧ u % 4 = 1 ∧ 8 * (2247 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨5, 13, 133, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2248 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2248 ∧ u % 4 = 1 ∧ 8 * (2248 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 17, 133, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2249 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2249 ∧ u % 4 = 1 ∧ 8 * (2249 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 69, 115, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2250 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2250 ∧ u % 4 = 1 ∧ 8 * (2250 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 17, 133, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2251 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2251 ∧ u % 4 = 1 ∧ 8 * (2251 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 29, 131, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2252 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2252 ∧ u % 4 = 1 ∧ 8 * (2252 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 37, 129, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2253 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2253 ∧ u % 4 = 1 ∧ 8 * (2253 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 29, 131, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2254 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2254 ∧ u % 4 = 1 ∧ 8 * (2254 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 49, 125, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2255 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2255 ∧ u % 4 = 1 ∧ 8 * (2255 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨10, 21, 131, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2256 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2256 ∧ u % 4 = 1 ∧ 8 * (2256 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 49, 125, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2257 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2257 ∧ u % 4 = 1 ∧ 8 * (2257 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 133, 19, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2258 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2258 ∧ u % 4 = 1 ∧ 8 * (2258 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 93, 97, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2259 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2259 ∧ u % 4 = 1 ∧ 8 * (2259 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 133, 19, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2260 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2260 ∧ u % 4 = 1 ∧ 8 * (2260 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 93, 97, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2261 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2261 ∧ u % 4 = 1 ∧ 8 * (2261 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨4, 37, 129, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2262 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2262 ∧ u % 4 = 1 ∧ 8 * (2262 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 133, 19, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2263 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2263 ∧ u % 4 = 1 ∧ 8 * (2263 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 73, 113, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2264 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2264 ∧ u % 4 = 1 ∧ 8 * (2264 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨7, 57, 121, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2265 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2265 ∧ u % 4 = 1 ∧ 8 * (2265 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 73, 113, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2266 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2266 ∧ u % 4 = 1 ∧ 8 * (2266 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 89, 101, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2267 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2267 ∧ u % 4 = 1 ∧ 8 * (2267 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 21, 133, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2268 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2268 ∧ u % 4 = 1 ∧ 8 * (2268 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 89, 101, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2269 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2269 ∧ u % 4 = 1 ∧ 8 * (2269 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 21, 133, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2270 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2270 ∧ u % 4 = 1 ∧ 8 * (2270 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 45, 127, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2271 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2271 ∧ u % 4 = 1 ∧ 8 * (2271 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 129, 39, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2272 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2272 ∧ u % 4 = 1 ∧ 8 * (2272 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 45, 127, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2273 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2273 ∧ u % 4 = 1 ∧ 8 * (2273 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 117, 67, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2274 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2274 ∧ u % 4 = 1 ∧ 8 * (2274 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨6, 49, 125, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2275 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2275 ∧ u % 4 = 1 ∧ 8 * (2275 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 117, 67, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2276 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2276 ∧ u % 4 = 1 ∧ 8 * (2276 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 129, 39, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2277 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2277 ∧ u % 4 = 1 ∧ 8 * (2277 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨5, 73, 113, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2278 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2278 ∧ u % 4 = 1 ∧ 8 * (2278 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 133, 23, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2279 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2279 ∧ u % 4 = 1 ∧ 8 * (2279 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 1, 135, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2280 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2280 ∧ u % 4 = 1 ∧ 8 * (2280 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 133, 23, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2281 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2281 ∧ u % 4 = 1 ∧ 8 * (2281 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 1, 135, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2282 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2282 ∧ u % 4 = 1 ∧ 8 * (2282 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 5, 135, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2283 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2283 ∧ u % 4 = 1 ∧ 8 * (2283 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 133, 23, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2284 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2284 ∧ u % 4 = 1 ∧ 8 * (2284 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 5, 135, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2285 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2285 ∧ u % 4 = 1 ∧ 8 * (2285 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨5, 129, 39, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2286 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2286 ∧ u % 4 = 1 ∧ 8 * (2286 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨6, 89, 101, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2287 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2287 ∧ u % 4 = 1 ∧ 8 * (2287 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 5, 135, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2288 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2288 ∧ u % 4 = 1 ∧ 8 * (2288 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨4, 1, 135, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2289 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2289 ∧ u % 4 = 1 ∧ 8 * (2289 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 9, 135, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2290 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2290 ∧ u % 4 = 1 ∧ 8 * (2290 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 25, 133, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2291 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2291 ∧ u % 4 = 1 ∧ 8 * (2291 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 41, 129, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2292 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2292 ∧ u % 4 = 1 ∧ 8 * (2292 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 25, 133, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2293 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2293 ∧ u % 4 = 1 ∧ 8 * (2293 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨2, 41, 129, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2294 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2294 ∧ u % 4 = 1 ∧ 8 * (2294 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 9, 135, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2295 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2295 ∧ u % 4 = 1 ∧ 8 * (2295 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨3, 25, 133, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2296 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2296 ∧ u % 4 = 1 ∧ 8 * (2296 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 61, 121, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2297 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2297 ∧ u % 4 = 1 ∧ 8 * (2297 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨7, 45, 127, Or.inl (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2298 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2298 ∧ u % 4 = 1 ∧ 8 * (2298 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 57, 123, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2299 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2299 ∧ u % 4 = 1 ∧ 8 * (2299 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 65, 119, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2300 : ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ 2300 ∧ u % 4 = 1 ∧ 8 * (2300 - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 :=
  ⟨1, 13, 135, Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩

private theorem block_2151_2175 (n : ℕ) (hlo : 2151 ≤ n) (hhi : n ≤ 2175) :
    ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ n ∧ u % 4 = 1 ∧ 8 * (n - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 := by
  interval_cases n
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
private theorem block_2176_2200 (n : ℕ) (hlo : 2176 ≤ n) (hhi : n ≤ 2200) :
    ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ n ∧ u % 4 = 1 ∧ 8 * (n - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 := by
  interval_cases n
  · exact exists_2176
  · exact exists_2177
  · exact exists_2178
  · exact exists_2179
  · exact exists_2180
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
private theorem block_2201_2225 (n : ℕ) (hlo : 2201 ≤ n) (hhi : n ≤ 2225) :
    ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ n ∧ u % 4 = 1 ∧ 8 * (n - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 := by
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
  · exact exists_2221
  · exact exists_2222
  · exact exists_2223
  · exact exists_2224
  · exact exists_2225
private theorem block_2226_2250 (n : ℕ) (hlo : 2226 ≤ n) (hhi : n ≤ 2250) :
    ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ n ∧ u % 4 = 1 ∧ 8 * (n - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 := by
  interval_cases n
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
private theorem block_2251_2275 (n : ℕ) (hlo : 2251 ≤ n) (hhi : n ≤ 2275) :
    ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ n ∧ u % 4 = 1 ∧ 8 * (n - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 := by
  interval_cases n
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
private theorem block_2276_2300 (n : ℕ) (hlo : 2276 ≤ n) (hhi : n ≤ 2300) :
    ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ n ∧ u % 4 = 1 ∧ 8 * (n - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 := by
  interval_cases n
  · exact exists_2276
  · exact exists_2277
  · exact exists_2278
  · exact exists_2279
  · exact exists_2280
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

private theorem of_range (n : ℕ) (hlo : 2151 ≤ n) (hN : n ≤ 2300) :
    ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ n ∧ u % 4 = 1 ∧ 8 * (n - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2 := by
  rcases Nat.lt_or_ge n 2176 with h2176 | h2176
  · exact block_2151_2175 n hlo (Nat.lt_succ_iff.mp h2176)
  rcases Nat.lt_or_ge n 2201 with h2201 | h2201
  · exact block_2176_2200 n h2176 (Nat.lt_succ_iff.mp h2201)
  rcases Nat.lt_or_ge n 2226 with h2226 | h2226
  · exact block_2201_2225 n h2201 (Nat.lt_succ_iff.mp h2226)
  rcases Nat.lt_or_ge n 2251 with h2251 | h2251
  · exact block_2226_2250 n h2226 (Nat.lt_succ_iff.mp h2251)
  rcases Nat.lt_or_ge n 2276 with h2276 | h2276
  · exact block_2251_2275 n h2251 (Nat.lt_succ_iff.mp h2276)
  exact block_2276_2300 n h2276 hN

def H1 : Prop := ∀ n : ℕ, 2150 < n → n ≤ 2300 → ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ n ∧ u % 4 = 1 ∧ 8 * (n - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2

def H2 : Prop := ∀ n : ℕ, 2300 < n → ∃ z u v : ℕ, OMA.S_oeis_a264025.PP z ∧ z * (z + 1) / 2 ≤ n ∧ u % 4 = 1 ∧ 8 * (n - z * (z + 1) / 2) + 2 = u ^ 2 + v ^ 2

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 2151 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a264025_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 2300
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a264025_R1_H2_R1_H2_R1_H2_R1
