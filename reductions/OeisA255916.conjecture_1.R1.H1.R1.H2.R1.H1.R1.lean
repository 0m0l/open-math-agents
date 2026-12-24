import OMAReductions.R_OeisA255916_conjecture_1_R1_H1_R1_H2_R1
import Mathlib

/-
  Every even n with 8169 ≤ n ≤ 8468 satisfies OeisA255916.H1.
  The leftover is every even n > 8468.
-/

namespace OMA.R_OeisA255916_conjecture_1_R1_H1_R1_H2_R1_H1_R1

private theorem exists_8169 (he : Even 8169) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8169 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8170 (_ : Even 8170) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8170 : ℤ) + 44 :=
  ⟨13, -51, 79, by norm_num⟩
private theorem exists_8171 (he : Even 8171) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8171 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8172 (_ : Even 8172) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8172 : ℤ) + 44 :=
  ⟨38, -50, 93, by norm_num⟩
private theorem exists_8173 (he : Even 8173) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8173 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8174 (_ : Even 8174) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8174 : ℤ) + 44 :=
  ⟨23, -52, 39, by norm_num⟩
private theorem exists_8175 (he : Even 8175) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8175 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8176 (_ : Even 8176) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8176 : ℤ) + 44 :=
  ⟨16, -52, 44, by norm_num⟩
private theorem exists_8177 (he : Even 8177) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8177 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8178 (_ : Even 8178) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8178 : ℤ) + 44 :=
  ⟨26, -52, 37, by norm_num⟩
private theorem exists_8179 (he : Even 8179) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8179 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8180 (_ : Even 8180) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8180 : ℤ) + 44 :=
  ⟨13, -52, 46, by norm_num⟩
private theorem exists_8181 (he : Even 8181) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8181 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8182 (_ : Even 8182) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8182 : ℤ) + 44 :=
  ⟨31, -52, 32, by norm_num⟩
private theorem exists_8183 (he : Even 8183) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8183 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8184 (_ : Even 8184) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8184 : ℤ) + 44 :=
  ⟨58, -51, 44, by norm_num⟩
private theorem exists_8185 (he : Even 8185) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8185 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8186 (_ : Even 8186) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8186 : ℤ) + 44 :=
  ⟨33, -52, 30, by norm_num⟩
private theorem exists_8187 (he : Even 8187) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8187 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8188 (_ : Even 8188) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8188 : ℤ) + 44 :=
  ⟨11, -51, 81, by norm_num⟩
private theorem exists_8189 (he : Even 8189) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8189 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8190 (_ : Even 8190) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8190 : ℤ) + 44 :=
  ⟨61, -51, 39, by norm_num⟩
private theorem exists_8191 (he : Even 8191) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8191 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8192 (_ : Even 8192) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8192 : ℤ) + 44 :=
  ⟨88, -50, 11, by norm_num⟩
private theorem exists_8193 (he : Even 8193) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8193 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8194 (_ : Even 8194) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8194 : ℤ) + 44 :=
  ⟨68, -51, 18, by norm_num⟩
private theorem exists_8195 (he : Even 8195) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8195 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8196 (_ : Even 8196) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8196 : ℤ) + 44 :=
  ⟨18, -52, 46, by norm_num⟩
private theorem exists_8197 (he : Even 8197) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8197 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8198 (_ : Even 8198) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8198 : ℤ) + 44 :=
  ⟨3, -52, 51, by norm_num⟩
private theorem exists_8199 (he : Even 8199) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8199 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8200 (_ : Even 8200) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8200 : ℤ) + 44 :=
  ⟨28, -52, 39, by norm_num⟩
private theorem exists_8201 (he : Even 8201) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8201 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8202 (_ : Even 8202) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8202 : ℤ) + 44 :=
  ⟨38, -52, 25, by norm_num⟩
private theorem exists_8203 (he : Even 8203) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8203 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8204 (_ : Even 8204) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8204 : ℤ) + 44 :=
  ⟨8, -52, 51, by norm_num⟩
private theorem exists_8205 (he : Even 8205) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8205 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8206 (_ : Even 8206) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8206 : ℤ) + 44 :=
  ⟨43, -52, 11, by norm_num⟩
private theorem exists_8207 (he : Even 8207) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8207 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8208 (_ : Even 8208) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8208 : ℤ) + 44 :=
  ⟨21, -52, 46, by norm_num⟩
private theorem exists_8209 (he : Even 8209) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8209 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8210 (_ : Even 8210) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8210 : ℤ) + 44 :=
  ⟨11, -52, 51, by norm_num⟩
private theorem exists_8211 (he : Even 8211) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8211 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8212 (_ : Even 8212) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8212 : ℤ) + 44 :=
  ⟨1, -52, 53, by norm_num⟩
private theorem exists_8213 (he : Even 8213) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8213 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8214 (_ : Even 8214) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8214 : ℤ) + 44 :=
  ⟨86, -50, 30, by norm_num⟩
private theorem exists_8215 (he : Even 8215) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8215 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8216 (_ : Even 8216) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8216 : ℤ) + 44 :=
  ⟨6, -52, 53, by norm_num⟩
private theorem exists_8217 (he : Even 8217) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8217 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8218 (_ : Even 8218) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8218 : ℤ) + 44 :=
  ⟨31, -52, 39, by norm_num⟩
private theorem exists_8219 (he : Even 8219) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8219 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8220 (_ : Even 8220) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8220 : ℤ) + 44 :=
  ⟨33, -52, 37, by norm_num⟩
private theorem exists_8221 (he : Even 8221) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8221 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8222 (_ : Even 8222) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8222 : ℤ) + 44 :=
  ⟨38, -52, 30, by norm_num⟩
private theorem exists_8223 (he : Even 8223) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8223 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8224 (_ : Even 8224) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8224 : ℤ) + 44 :=
  ⟨16, -52, 51, by norm_num⟩
private theorem exists_8225 (he : Even 8225) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8225 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8226 (_ : Even 8226) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8226 : ℤ) + 44 :=
  ⟨41, -52, 25, by norm_num⟩
private theorem exists_8227 (he : Even 8227) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8227 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8228 (_ : Even 8228) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8228 : ℤ) + 44 :=
  ⟨18, -49, 123, by norm_num⟩
private theorem exists_8229 (he : Even 8229) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8229 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8230 (_ : Even 8230) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8230 : ℤ) + 44 :=
  ⟨13, -52, 53, by norm_num⟩
private theorem exists_8231 (he : Even 8231) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8231 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8232 (_ : Even 8232) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8232 : ℤ) + 44 :=
  ⟨26, -52, 46, by norm_num⟩
private theorem exists_8233 (he : Even 8233) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8233 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8234 (_ : Even 8234) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8234 : ℤ) + 44 :=
  ⟨83, -48, 100, by norm_num⟩
private theorem exists_8235 (he : Even 8235) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8235 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8236 (_ : Even 8236) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8236 : ℤ) + 44 :=
  ⟨43, -52, 23, by norm_num⟩
private theorem exists_8237 (he : Even 8237) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8237 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8238 (_ : Even 8238) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8238 : ℤ) + 44 :=
  ⟨11, -50, 107, by norm_num⟩
private theorem exists_8239 (he : Even 8239) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8239 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8240 (_ : Even 8240) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8240 : ℤ) + 44 :=
  ⟨43, -50, 95, by norm_num⟩
private theorem exists_8241 (he : Even 8241) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8241 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8242 (_ : Even 8242) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8242 : ℤ) + 44 :=
  ⟨8, -51, 86, by norm_num⟩
private theorem exists_8243 (he : Even 8243) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8243 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8244 (_ : Even 8244) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8244 : ℤ) + 44 :=
  ⟨48, -52, 4, by norm_num⟩
private theorem exists_8245 (he : Even 8245) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8245 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8246 (_ : Even 8246) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8246 : ℤ) + 44 :=
  ⟨18, -52, 53, by norm_num⟩
private theorem exists_8247 (he : Even 8247) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8247 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8248 (_ : Even 8248) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8248 : ℤ) + 44 :=
  ⟨31, -52, 44, by norm_num⟩
private theorem exists_8249 (he : Even 8249) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8249 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8250 (_ : Even 8250) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8250 : ℤ) + 44 :=
  ⟨73, -51, 11, by norm_num⟩
private theorem exists_8251 (he : Even 8251) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8251 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8252 (_ : Even 8252) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8252 : ℤ) + 44 :=
  ⟨1, -52, 58, by norm_num⟩
private theorem exists_8253 (he : Even 8253) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8253 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8254 (_ : Even 8254) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8254 : ℤ) + 44 :=
  ⟨66, -51, 39, by norm_num⟩
private theorem exists_8255 (he : Even 8255) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8255 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8256 (_ : Even 8256) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8256 : ℤ) + 44 :=
  ⟨6, -52, 58, by norm_num⟩
private theorem exists_8257 (he : Even 8257) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8257 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8258 (_ : Even 8258) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8258 : ℤ) + 44 :=
  ⟨21, -52, 53, by norm_num⟩
private theorem exists_8259 (he : Even 8259) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8259 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8260 (_ : Even 8260) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8260 : ℤ) + 44 :=
  ⟨1, -51, 88, by norm_num⟩
private theorem exists_8261 (he : Even 8261) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8261 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8262 (_ : Even 8262) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8262 : ℤ) + 44 :=
  ⟨48, -52, 16, by norm_num⟩
private theorem exists_8263 (he : Even 8263) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8263 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8264 (_ : Even 8264) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8264 : ℤ) + 44 :=
  ⟨6, -51, 88, by norm_num⟩
private theorem exists_8265 (he : Even 8265) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8265 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8266 (_ : Even 8266) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8266 : ℤ) + 44 :=
  ⟨1, -48, 142, by norm_num⟩
private theorem exists_8267 (he : Even 8267) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8267 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8268 (_ : Even 8268) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8268 : ℤ) + 44 :=
  ⟨61, -51, 51, by norm_num⟩
private theorem exists_8269 (he : Even 8269) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8269 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8270 (_ : Even 8270) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8270 : ℤ) + 44 :=
  ⟨3, -52, 60, by norm_num⟩
private theorem exists_8271 (he : Even 8271) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8271 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8272 (_ : Even 8272) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8272 : ℤ) + 44 :=
  ⟨43, -52, 32, by norm_num⟩
private theorem exists_8273 (he : Even 8273) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8273 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8274 (_ : Even 8274) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8274 : ℤ) + 44 :=
  ⟨33, -52, 46, by norm_num⟩
private theorem exists_8275 (he : Even 8275) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8275 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8276 (_ : Even 8276) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8276 : ℤ) + 44 :=
  ⟨8, -52, 60, by norm_num⟩
private theorem exists_8277 (he : Even 8277) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8277 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8278 (_ : Even 8278) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8278 : ℤ) + 44 :=
  ⟨28, -52, 51, by norm_num⟩
private theorem exists_8279 (he : Even 8279) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8279 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8280 (_ : Even 8280) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8280 : ℤ) + 44 :=
  ⟨41, -52, 37, by norm_num⟩
private theorem exists_8281 (he : Even 8281) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8281 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8282 (_ : Even 8282) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8282 : ℤ) + 44 :=
  ⟨11, -52, 60, by norm_num⟩
private theorem exists_8283 (he : Even 8283) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8283 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8284 (_ : Even 8284) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8284 : ℤ) + 44 :=
  ⟨66, -51, 44, by norm_num⟩
private theorem exists_8285 (he : Even 8285) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8285 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8286 (_ : Even 8286) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8286 : ℤ) + 44 :=
  ⟨18, -52, 58, by norm_num⟩
private theorem exists_8287 (he : Even 8287) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8287 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8288 (_ : Even 8288) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8288 : ℤ) + 44 :=
  ⟨6, -49, 128, by norm_num⟩
private theorem exists_8289 (he : Even 8289) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8289 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8290 (_ : Even 8290) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8290 : ℤ) + 44 :=
  ⟨46, -52, 30, by norm_num⟩
private theorem exists_8291 (he : Even 8291) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8291 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8292 (_ : Even 8292) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8292 : ℤ) + 44 :=
  ⟨51, -52, 16, by norm_num⟩
private theorem exists_8293 (he : Even 8293) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8293 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8294 (_ : Even 8294) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8294 : ℤ) + 44 :=
  ⟨53, -52, 2, by norm_num⟩
private theorem exists_8295 (he : Even 8295) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8295 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8296 (_ : Even 8296) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8296 : ℤ) + 44 :=
  ⟨16, -52, 60, by norm_num⟩
private theorem exists_8297 (he : Even 8297) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8297 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8298 (_ : Even 8298) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8298 : ℤ) + 44 :=
  ⟨21, -52, 58, by norm_num⟩
private theorem exists_8299 (he : Even 8299) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8299 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8300 (_ : Even 8300) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8300 : ℤ) + 44 :=
  ⟨53, -52, 9, by norm_num⟩
private theorem exists_8301 (he : Even 8301) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8301 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8302 (_ : Even 8302) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8302 : ℤ) + 44 :=
  ⟨21, -50, 109, by norm_num⟩
private theorem exists_8303 (he : Even 8303) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8303 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8304 (_ : Even 8304) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8304 : ℤ) + 44 :=
  ⟨58, -51, 60, by norm_num⟩
private theorem exists_8305 (he : Even 8305) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8305 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8306 (_ : Even 8306) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8306 : ℤ) + 44 :=
  ⟨21, -51, 88, by norm_num⟩
private theorem exists_8307 (he : Even 8307) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8307 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8308 (_ : Even 8308) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8308 : ℤ) + 44 :=
  ⟨43, -52, 39, by norm_num⟩
private theorem exists_8309 (he : Even 8309) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8309 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8310 (_ : Even 8310) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8310 : ℤ) + 44 :=
  ⟨38, -52, 46, by norm_num⟩
private theorem exists_8311 (he : Even 8311) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8311 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8312 (_ : Even 8312) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8312 : ℤ) + 44 :=
  ⟨51, -52, 23, by norm_num⟩
private theorem exists_8313 (he : Even 8313) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8313 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8314 (_ : Even 8314) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8314 : ℤ) + 44 :=
  ⟨1, -52, 65, by norm_num⟩
private theorem exists_8315 (he : Even 8315) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8315 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8316 (_ : Even 8316) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8316 : ℤ) + 44 :=
  ⟨28, -51, 86, by norm_num⟩
private theorem exists_8317 (he : Even 8317) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8317 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8318 (_ : Even 8318) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8318 : ℤ) + 44 :=
  ⟨6, -52, 65, by norm_num⟩
private theorem exists_8319 (he : Even 8319) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8319 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8320 (_ : Even 8320) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8320 : ℤ) + 44 :=
  ⟨68, -50, 79, by norm_num⟩
private theorem exists_8321 (he : Even 8321) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8321 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8322 (_ : Even 8322) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8322 : ℤ) + 44 :=
  ⟨1, -53, 4, by norm_num⟩
private theorem exists_8323 (he : Even 8323) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8323 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8324 (_ : Even 8324) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8324 : ℤ) + 44 :=
  ⟨23, -52, 60, by norm_num⟩
private theorem exists_8325 (he : Even 8325) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8325 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8326 (_ : Even 8326) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8326 : ℤ) + 44 :=
  ⟨6, -53, 4, by norm_num⟩
private theorem exists_8327 (he : Even 8327) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8327 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8328 (_ : Even 8328) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8328 : ℤ) + 44 :=
  ⟨3, -53, 9, by norm_num⟩
private theorem exists_8329 (he : Even 8329) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8329 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8330 (_ : Even 8330) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8330 : ℤ) + 44 :=
  ⟨1, -53, 11, by norm_num⟩
private theorem exists_8331 (he : Even 8331) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8331 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8332 (_ : Even 8332) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8332 : ℤ) + 44 :=
  ⟨13, -52, 65, by norm_num⟩
private theorem exists_8333 (he : Even 8333) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8333 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8334 (_ : Even 8334) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8334 : ℤ) + 44 :=
  ⟨6, -53, 11, by norm_num⟩
private theorem exists_8335 (he : Even 8335) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8335 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8336 (_ : Even 8336) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8336 : ℤ) + 44 :=
  ⟨56, -52, 11, by norm_num⟩
private theorem exists_8337 (he : Even 8337) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8337 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8338 (_ : Even 8338) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8338 : ℤ) + 44 :=
  ⟨43, -52, 44, by norm_num⟩
private theorem exists_8339 (he : Even 8339) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8339 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8340 (_ : Even 8340) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8340 : ℤ) + 44 :=
  ⟨1, -53, 16, by norm_num⟩
private theorem exists_8341 (he : Even 8341) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8341 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8342 (_ : Even 8342) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8342 : ℤ) + 44 :=
  ⟨38, -49, 123, by norm_num⟩
private theorem exists_8343 (he : Even 8343) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8343 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8344 (_ : Even 8344) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8344 : ℤ) + 44 :=
  ⟨6, -53, 16, by norm_num⟩
private theorem exists_8345 (he : Even 8345) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8345 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8346 (_ : Even 8346) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8346 : ℤ) + 44 :=
  ⟨3, -53, 18, by norm_num⟩
private theorem exists_8347 (he : Even 8347) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8347 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8348 (_ : Even 8348) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8348 : ℤ) + 44 :=
  ⟨13, -53, 11, by norm_num⟩
private theorem exists_8349 (he : Even 8349) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8349 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8350 (_ : Even 8350) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8350 : ℤ) + 44 :=
  ⟨28, -52, 60, by norm_num⟩
private theorem exists_8351 (he : Even 8351) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8351 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8352 (_ : Even 8352) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8352 : ℤ) + 44 :=
  ⟨8, -53, 18, by norm_num⟩
private theorem exists_8353 (he : Even 8353) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8353 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8354 (_ : Even 8354) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8354 : ℤ) + 44 :=
  ⟨16, -53, 9, by norm_num⟩
private theorem exists_8355 (he : Even 8355) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8355 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8356 (_ : Even 8356) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8356 : ℤ) + 44 :=
  ⟨18, -53, 4, by norm_num⟩
private theorem exists_8357 (he : Even 8357) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8357 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8358 (_ : Even 8358) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8358 : ℤ) + 44 :=
  ⟨11, -53, 18, by norm_num⟩
private theorem exists_8359 (he : Even 8359) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8359 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8360 (_ : Even 8360) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8360 : ℤ) + 44 :=
  ⟨1, -53, 23, by norm_num⟩
private theorem exists_8361 (he : Even 8361) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8361 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8362 (_ : Even 8362) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8362 : ℤ) + 44 :=
  ⟨51, -51, 74, by norm_num⟩
private theorem exists_8363 (he : Even 8363) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8363 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8364 (_ : Even 8364) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8364 : ℤ) + 44 :=
  ⟨6, -53, 23, by norm_num⟩
private theorem exists_8365 (he : Even 8365) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8365 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8366 (_ : Even 8366) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8366 : ℤ) + 44 :=
  ⟨56, -52, 23, by norm_num⟩
private theorem exists_8367 (he : Even 8367) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8367 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8368 (_ : Even 8368) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8368 : ℤ) + 44 :=
  ⟨3, -53, 25, by norm_num⟩
private theorem exists_8369 (he : Even 8369) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8369 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8370 (_ : Even 8370) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8370 : ℤ) + 44 :=
  ⟨13, -51, 95, by norm_num⟩
private theorem exists_8371 (he : Even 8371) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8371 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8372 (_ : Even 8372) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8372 : ℤ) + 44 :=
  ⟨16, -53, 18, by norm_num⟩
private theorem exists_8373 (he : Even 8373) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8373 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8374 (_ : Even 8374) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8374 : ℤ) + 44 :=
  ⟨8, -53, 25, by norm_num⟩
private theorem exists_8375 (he : Even 8375) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8375 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8376 (_ : Even 8376) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8376 : ℤ) + 44 :=
  ⟨21, -53, 11, by norm_num⟩
private theorem exists_8377 (he : Even 8377) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8377 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8378 (_ : Even 8378) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8378 : ℤ) + 44 :=
  ⟨13, -53, 23, by norm_num⟩
private theorem exists_8379 (he : Even 8379) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8379 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8380 (_ : Even 8380) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8380 : ℤ) + 44 :=
  ⟨11, -53, 25, by norm_num⟩
private theorem exists_8381 (he : Even 8381) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8381 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8382 (_ : Even 8382) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8382 : ℤ) + 44 :=
  ⟨23, -53, 9, by norm_num⟩
private theorem exists_8383 (he : Even 8383) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8383 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8384 (_ : Even 8384) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8384 : ℤ) + 44 :=
  ⟨3, -52, 72, by norm_num⟩
private theorem exists_8385 (he : Even 8385) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8385 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8386 (_ : Even 8386) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8386 : ℤ) + 44 :=
  ⟨21, -53, 16, by norm_num⟩
private theorem exists_8387 (he : Even 8387) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8387 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8388 (_ : Even 8388) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8388 : ℤ) + 44 :=
  ⟨3, -53, 30, by norm_num⟩
private theorem exists_8389 (he : Even 8389) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8389 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8390 (_ : Even 8390) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8390 : ℤ) + 44 :=
  ⟨8, -52, 72, by norm_num⟩
private theorem exists_8391 (he : Even 8391) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8391 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8392 (_ : Even 8392) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8392 : ℤ) + 44 :=
  ⟨26, -53, 4, by norm_num⟩
private theorem exists_8393 (he : Even 8393) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8393 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8394 (_ : Even 8394) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8394 : ℤ) + 44 :=
  ⟨8, -53, 30, by norm_num⟩
private theorem exists_8395 (he : Even 8395) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8395 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8396 (_ : Even 8396) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8396 : ℤ) + 44 :=
  ⟨1, -53, 32, by norm_num⟩
private theorem exists_8397 (he : Even 8397) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8397 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8398 (_ : Even 8398) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8398 : ℤ) + 44 :=
  ⟨21, -51, 95, by norm_num⟩
private theorem exists_8399 (he : Even 8399) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8399 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8400 (_ : Even 8400) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8400 : ℤ) + 44 :=
  ⟨6, -53, 32, by norm_num⟩
private theorem exists_8401 (he : Even 8401) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8401 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8402 (_ : Even 8402) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8402 : ℤ) + 44 :=
  ⟨28, -53, 2, by norm_num⟩
private theorem exists_8403 (he : Even 8403) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8403 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8404 (_ : Even 8404) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8404 : ℤ) + 44 :=
  ⟨1, -52, 74, by norm_num⟩
private theorem exists_8405 (he : Even 8405) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8405 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8406 (_ : Even 8406) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8406 : ℤ) + 44 :=
  ⟨21, -53, 23, by norm_num⟩
private theorem exists_8407 (he : Even 8407) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8407 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8408 (_ : Even 8408) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8408 : ℤ) + 44 :=
  ⟨28, -53, 9, by norm_num⟩
private theorem exists_8409 (he : Even 8409) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8409 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8410 (_ : Even 8410) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8410 : ℤ) + 44 :=
  ⟨26, -53, 16, by norm_num⟩
private theorem exists_8411 (he : Even 8411) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8411 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8412 (_ : Even 8412) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8412 : ℤ) + 44 :=
  ⟨63, -52, 4, by norm_num⟩
private theorem exists_8413 (he : Even 8413) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8413 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8414 (_ : Even 8414) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8414 : ℤ) + 44 :=
  ⟨13, -53, 32, by norm_num⟩
private theorem exists_8415 (he : Even 8415) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8415 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8416 (_ : Even 8416) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8416 : ℤ) + 44 :=
  ⟨58, -52, 30, by norm_num⟩
private theorem exists_8417 (he : Even 8417) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8417 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8418 (_ : Even 8418) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8418 : ℤ) + 44 :=
  ⟨58, -51, 72, by norm_num⟩
private theorem exists_8419 (he : Even 8419) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8419 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8420 (_ : Even 8420) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8420 : ℤ) + 44 :=
  ⟨31, -53, 2, by norm_num⟩
private theorem exists_8421 (he : Even 8421) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8421 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8422 (_ : Even 8422) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8422 : ℤ) + 44 :=
  ⟨3, -53, 37, by norm_num⟩
private theorem exists_8423 (he : Even 8423) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8423 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8424 (_ : Even 8424) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8424 : ℤ) + 44 :=
  ⟨41, -52, 58, by norm_num⟩
private theorem exists_8425 (he : Even 8425) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8425 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8426 (_ : Even 8426) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8426 : ℤ) + 44 :=
  ⟨28, -53, 18, by norm_num⟩
private theorem exists_8427 (he : Even 8427) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8427 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8428 (_ : Even 8428) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8428 : ℤ) + 44 :=
  ⟨8, -53, 37, by norm_num⟩
private theorem exists_8429 (he : Even 8429) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8429 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8430 (_ : Even 8430) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8430 : ℤ) + 44 :=
  ⟨18, -53, 32, by norm_num⟩
private theorem exists_8431 (he : Even 8431) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8431 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8432 (_ : Even 8432) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8432 : ℤ) + 44 :=
  ⟨1, -53, 39, by norm_num⟩
private theorem exists_8433 (he : Even 8433) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8433 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8434 (_ : Even 8434) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8434 : ℤ) + 44 :=
  ⟨11, -53, 37, by norm_num⟩
private theorem exists_8435 (he : Even 8435) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8435 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8436 (_ : Even 8436) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8436 : ℤ) + 44 :=
  ⟨6, -53, 39, by norm_num⟩
private theorem exists_8437 (he : Even 8437) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8437 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8438 (_ : Even 8438) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8438 : ℤ) + 44 :=
  ⟨18, -52, 74, by norm_num⟩
private theorem exists_8439 (he : Even 8439) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8439 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8440 (_ : Even 8440) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8440 : ℤ) + 44 :=
  ⟨13, -51, 100, by norm_num⟩
private theorem exists_8441 (he : Even 8441) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8441 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8442 (_ : Even 8442) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8442 : ℤ) + 44 :=
  ⟨21, -53, 32, by norm_num⟩
private theorem exists_8443 (he : Even 8443) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8443 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8444 (_ : Even 8444) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8444 : ℤ) + 44 :=
  ⟨31, -53, 18, by norm_num⟩
private theorem exists_8445 (he : Even 8445) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8445 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8446 (_ : Even 8446) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8446 : ℤ) + 44 :=
  ⟨18, -48, 149, by norm_num⟩
private theorem exists_8447 (he : Even 8447) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8447 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8448 (_ : Even 8448) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8448 : ℤ) + 44 :=
  ⟨16, -53, 37, by norm_num⟩
private theorem exists_8449 (he : Even 8449) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8449 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8450 (_ : Even 8450) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8450 : ℤ) + 44 :=
  ⟨13, -53, 39, by norm_num⟩
private theorem exists_8451 (he : Even 8451) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8451 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8452 (_ : Even 8452) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8452 : ℤ) + 44 :=
  ⟨33, -53, 16, by norm_num⟩
private theorem exists_8453 (he : Even 8453) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8453 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8454 (_ : Even 8454) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8454 : ℤ) + 44 :=
  ⟨36, -53, 2, by norm_num⟩
private theorem exists_8455 (he : Even 8455) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8455 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8456 (_ : Even 8456) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8456 : ℤ) + 44 :=
  ⟨66, -52, 9, by norm_num⟩
private theorem exists_8457 (he : Even 8457) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8457 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8458 (_ : Even 8458) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8458 : ℤ) + 44 :=
  ⟨43, -52, 60, by norm_num⟩
private theorem exists_8459 (he : Even 8459) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8459 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8460 (_ : Even 8460) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8460 : ℤ) + 44 :=
  ⟨36, -53, 9, by norm_num⟩
private theorem exists_8461 (he : Even 8461) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8461 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8462 (_ : Even 8462) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8462 : ℤ) + 44 :=
  ⟨1, -53, 44, by norm_num⟩
private theorem exists_8463 (he : Even 8463) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8463 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8464 (_ : Even 8464) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8464 : ℤ) + 44 :=
  ⟨28, -52, 72, by norm_num⟩
private theorem exists_8465 (he : Even 8465) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8465 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8466 (_ : Even 8466) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8466 : ℤ) + 44 :=
  ⟨6, -53, 44, by norm_num⟩
private theorem exists_8467 (he : Even 8467) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8467 : ℤ) + 44 :=
  absurd he (by decide)
private theorem exists_8468 (_ : Even 8468) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8468 : ℤ) + 44 :=
  ⟨28, -53, 30, by norm_num⟩
private theorem exists_block_8169_8188 (n : ℕ) (hlo : 8169 ≤ n) (hhi : n ≤ 8188) (he : Even n) :
    ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (n : ℤ) + 44 := by
  interval_cases n
  · exact exists_8169 he
  · exact exists_8170 he
  · exact exists_8171 he
  · exact exists_8172 he
  · exact exists_8173 he
  · exact exists_8174 he
  · exact exists_8175 he
  · exact exists_8176 he
  · exact exists_8177 he
  · exact exists_8178 he
  · exact exists_8179 he
  · exact exists_8180 he
  · exact exists_8181 he
  · exact exists_8182 he
  · exact exists_8183 he
  · exact exists_8184 he
  · exact exists_8185 he
  · exact exists_8186 he
  · exact exists_8187 he
  · exact exists_8188 he
private theorem exists_block_8189_8208 (n : ℕ) (hlo : 8189 ≤ n) (hhi : n ≤ 8208) (he : Even n) :
    ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (n : ℤ) + 44 := by
  interval_cases n
  · exact exists_8189 he
  · exact exists_8190 he
  · exact exists_8191 he
  · exact exists_8192 he
  · exact exists_8193 he
  · exact exists_8194 he
  · exact exists_8195 he
  · exact exists_8196 he
  · exact exists_8197 he
  · exact exists_8198 he
  · exact exists_8199 he
  · exact exists_8200 he
  · exact exists_8201 he
  · exact exists_8202 he
  · exact exists_8203 he
  · exact exists_8204 he
  · exact exists_8205 he
  · exact exists_8206 he
  · exact exists_8207 he
  · exact exists_8208 he
private theorem exists_block_8209_8228 (n : ℕ) (hlo : 8209 ≤ n) (hhi : n ≤ 8228) (he : Even n) :
    ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (n : ℤ) + 44 := by
  interval_cases n
  · exact exists_8209 he
  · exact exists_8210 he
  · exact exists_8211 he
  · exact exists_8212 he
  · exact exists_8213 he
  · exact exists_8214 he
  · exact exists_8215 he
  · exact exists_8216 he
  · exact exists_8217 he
  · exact exists_8218 he
  · exact exists_8219 he
  · exact exists_8220 he
  · exact exists_8221 he
  · exact exists_8222 he
  · exact exists_8223 he
  · exact exists_8224 he
  · exact exists_8225 he
  · exact exists_8226 he
  · exact exists_8227 he
  · exact exists_8228 he
private theorem exists_block_8229_8248 (n : ℕ) (hlo : 8229 ≤ n) (hhi : n ≤ 8248) (he : Even n) :
    ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (n : ℤ) + 44 := by
  interval_cases n
  · exact exists_8229 he
  · exact exists_8230 he
  · exact exists_8231 he
  · exact exists_8232 he
  · exact exists_8233 he
  · exact exists_8234 he
  · exact exists_8235 he
  · exact exists_8236 he
  · exact exists_8237 he
  · exact exists_8238 he
  · exact exists_8239 he
  · exact exists_8240 he
  · exact exists_8241 he
  · exact exists_8242 he
  · exact exists_8243 he
  · exact exists_8244 he
  · exact exists_8245 he
  · exact exists_8246 he
  · exact exists_8247 he
  · exact exists_8248 he
private theorem exists_block_8249_8268 (n : ℕ) (hlo : 8249 ≤ n) (hhi : n ≤ 8268) (he : Even n) :
    ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (n : ℤ) + 44 := by
  interval_cases n
  · exact exists_8249 he
  · exact exists_8250 he
  · exact exists_8251 he
  · exact exists_8252 he
  · exact exists_8253 he
  · exact exists_8254 he
  · exact exists_8255 he
  · exact exists_8256 he
  · exact exists_8257 he
  · exact exists_8258 he
  · exact exists_8259 he
  · exact exists_8260 he
  · exact exists_8261 he
  · exact exists_8262 he
  · exact exists_8263 he
  · exact exists_8264 he
  · exact exists_8265 he
  · exact exists_8266 he
  · exact exists_8267 he
  · exact exists_8268 he
private theorem exists_block_8269_8288 (n : ℕ) (hlo : 8269 ≤ n) (hhi : n ≤ 8288) (he : Even n) :
    ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (n : ℤ) + 44 := by
  interval_cases n
  · exact exists_8269 he
  · exact exists_8270 he
  · exact exists_8271 he
  · exact exists_8272 he
  · exact exists_8273 he
  · exact exists_8274 he
  · exact exists_8275 he
  · exact exists_8276 he
  · exact exists_8277 he
  · exact exists_8278 he
  · exact exists_8279 he
  · exact exists_8280 he
  · exact exists_8281 he
  · exact exists_8282 he
  · exact exists_8283 he
  · exact exists_8284 he
  · exact exists_8285 he
  · exact exists_8286 he
  · exact exists_8287 he
  · exact exists_8288 he
private theorem exists_block_8289_8308 (n : ℕ) (hlo : 8289 ≤ n) (hhi : n ≤ 8308) (he : Even n) :
    ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (n : ℤ) + 44 := by
  interval_cases n
  · exact exists_8289 he
  · exact exists_8290 he
  · exact exists_8291 he
  · exact exists_8292 he
  · exact exists_8293 he
  · exact exists_8294 he
  · exact exists_8295 he
  · exact exists_8296 he
  · exact exists_8297 he
  · exact exists_8298 he
  · exact exists_8299 he
  · exact exists_8300 he
  · exact exists_8301 he
  · exact exists_8302 he
  · exact exists_8303 he
  · exact exists_8304 he
  · exact exists_8305 he
  · exact exists_8306 he
  · exact exists_8307 he
  · exact exists_8308 he
private theorem exists_block_8309_8328 (n : ℕ) (hlo : 8309 ≤ n) (hhi : n ≤ 8328) (he : Even n) :
    ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (n : ℤ) + 44 := by
  interval_cases n
  · exact exists_8309 he
  · exact exists_8310 he
  · exact exists_8311 he
  · exact exists_8312 he
  · exact exists_8313 he
  · exact exists_8314 he
  · exact exists_8315 he
  · exact exists_8316 he
  · exact exists_8317 he
  · exact exists_8318 he
  · exact exists_8319 he
  · exact exists_8320 he
  · exact exists_8321 he
  · exact exists_8322 he
  · exact exists_8323 he
  · exact exists_8324 he
  · exact exists_8325 he
  · exact exists_8326 he
  · exact exists_8327 he
  · exact exists_8328 he
private theorem exists_block_8329_8348 (n : ℕ) (hlo : 8329 ≤ n) (hhi : n ≤ 8348) (he : Even n) :
    ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (n : ℤ) + 44 := by
  interval_cases n
  · exact exists_8329 he
  · exact exists_8330 he
  · exact exists_8331 he
  · exact exists_8332 he
  · exact exists_8333 he
  · exact exists_8334 he
  · exact exists_8335 he
  · exact exists_8336 he
  · exact exists_8337 he
  · exact exists_8338 he
  · exact exists_8339 he
  · exact exists_8340 he
  · exact exists_8341 he
  · exact exists_8342 he
  · exact exists_8343 he
  · exact exists_8344 he
  · exact exists_8345 he
  · exact exists_8346 he
  · exact exists_8347 he
  · exact exists_8348 he
private theorem exists_block_8349_8368 (n : ℕ) (hlo : 8349 ≤ n) (hhi : n ≤ 8368) (he : Even n) :
    ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (n : ℤ) + 44 := by
  interval_cases n
  · exact exists_8349 he
  · exact exists_8350 he
  · exact exists_8351 he
  · exact exists_8352 he
  · exact exists_8353 he
  · exact exists_8354 he
  · exact exists_8355 he
  · exact exists_8356 he
  · exact exists_8357 he
  · exact exists_8358 he
  · exact exists_8359 he
  · exact exists_8360 he
  · exact exists_8361 he
  · exact exists_8362 he
  · exact exists_8363 he
  · exact exists_8364 he
  · exact exists_8365 he
  · exact exists_8366 he
  · exact exists_8367 he
  · exact exists_8368 he
private theorem exists_block_8369_8388 (n : ℕ) (hlo : 8369 ≤ n) (hhi : n ≤ 8388) (he : Even n) :
    ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (n : ℤ) + 44 := by
  interval_cases n
  · exact exists_8369 he
  · exact exists_8370 he
  · exact exists_8371 he
  · exact exists_8372 he
  · exact exists_8373 he
  · exact exists_8374 he
  · exact exists_8375 he
  · exact exists_8376 he
  · exact exists_8377 he
  · exact exists_8378 he
  · exact exists_8379 he
  · exact exists_8380 he
  · exact exists_8381 he
  · exact exists_8382 he
  · exact exists_8383 he
  · exact exists_8384 he
  · exact exists_8385 he
  · exact exists_8386 he
  · exact exists_8387 he
  · exact exists_8388 he
private theorem exists_block_8389_8408 (n : ℕ) (hlo : 8389 ≤ n) (hhi : n ≤ 8408) (he : Even n) :
    ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (n : ℤ) + 44 := by
  interval_cases n
  · exact exists_8389 he
  · exact exists_8390 he
  · exact exists_8391 he
  · exact exists_8392 he
  · exact exists_8393 he
  · exact exists_8394 he
  · exact exists_8395 he
  · exact exists_8396 he
  · exact exists_8397 he
  · exact exists_8398 he
  · exact exists_8399 he
  · exact exists_8400 he
  · exact exists_8401 he
  · exact exists_8402 he
  · exact exists_8403 he
  · exact exists_8404 he
  · exact exists_8405 he
  · exact exists_8406 he
  · exact exists_8407 he
  · exact exists_8408 he
private theorem exists_block_8409_8428 (n : ℕ) (hlo : 8409 ≤ n) (hhi : n ≤ 8428) (he : Even n) :
    ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (n : ℤ) + 44 := by
  interval_cases n
  · exact exists_8409 he
  · exact exists_8410 he
  · exact exists_8411 he
  · exact exists_8412 he
  · exact exists_8413 he
  · exact exists_8414 he
  · exact exists_8415 he
  · exact exists_8416 he
  · exact exists_8417 he
  · exact exists_8418 he
  · exact exists_8419 he
  · exact exists_8420 he
  · exact exists_8421 he
  · exact exists_8422 he
  · exact exists_8423 he
  · exact exists_8424 he
  · exact exists_8425 he
  · exact exists_8426 he
  · exact exists_8427 he
  · exact exists_8428 he
private theorem exists_block_8429_8448 (n : ℕ) (hlo : 8429 ≤ n) (hhi : n ≤ 8448) (he : Even n) :
    ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (n : ℤ) + 44 := by
  interval_cases n
  · exact exists_8429 he
  · exact exists_8430 he
  · exact exists_8431 he
  · exact exists_8432 he
  · exact exists_8433 he
  · exact exists_8434 he
  · exact exists_8435 he
  · exact exists_8436 he
  · exact exists_8437 he
  · exact exists_8438 he
  · exact exists_8439 he
  · exact exists_8440 he
  · exact exists_8441 he
  · exact exists_8442 he
  · exact exists_8443 he
  · exact exists_8444 he
  · exact exists_8445 he
  · exact exists_8446 he
  · exact exists_8447 he
  · exact exists_8448 he
private theorem exists_block_8449_8468 (n : ℕ) (hlo : 8449 ≤ n) (hhi : n ≤ 8468) (he : Even n) :
    ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (n : ℤ) + 44 := by
  interval_cases n
  · exact exists_8449 he
  · exact exists_8450 he
  · exact exists_8451 he
  · exact exists_8452 he
  · exact exists_8453 he
  · exact exists_8454 he
  · exact exists_8455 he
  · exact exists_8456 he
  · exact exists_8457 he
  · exact exists_8458 he
  · exact exists_8459 he
  · exact exists_8460 he
  · exact exists_8461 he
  · exact exists_8462 he
  · exact exists_8463 he
  · exact exists_8464 he
  · exact exists_8465 he
  · exact exists_8466 he
  · exact exists_8467 he
  · exact exists_8468 he

private theorem exists_of_range (n : ℕ) (hn : 8168 < n) (hN : n ≤ 8468) (he : Even n) :
    ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (n : ℤ) + 44 := by
  rcases Nat.lt_or_ge n 8189 with h8189 | h8189
  · exact exists_block_8169_8188 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h8189) he
  rcases Nat.lt_or_ge n 8209 with h8209 | h8209
  · exact exists_block_8189_8208 n h8189 (Nat.lt_succ_iff.mp h8209) he
  rcases Nat.lt_or_ge n 8229 with h8229 | h8229
  · exact exists_block_8209_8228 n h8209 (Nat.lt_succ_iff.mp h8229) he
  rcases Nat.lt_or_ge n 8249 with h8249 | h8249
  · exact exists_block_8229_8248 n h8229 (Nat.lt_succ_iff.mp h8249) he
  rcases Nat.lt_or_ge n 8269 with h8269 | h8269
  · exact exists_block_8249_8268 n h8249 (Nat.lt_succ_iff.mp h8269) he
  rcases Nat.lt_or_ge n 8289 with h8289 | h8289
  · exact exists_block_8269_8288 n h8269 (Nat.lt_succ_iff.mp h8289) he
  rcases Nat.lt_or_ge n 8309 with h8309 | h8309
  · exact exists_block_8289_8308 n h8289 (Nat.lt_succ_iff.mp h8309) he
  rcases Nat.lt_or_ge n 8329 with h8329 | h8329
  · exact exists_block_8309_8328 n h8309 (Nat.lt_succ_iff.mp h8329) he
  rcases Nat.lt_or_ge n 8349 with h8349 | h8349
  · exact exists_block_8329_8348 n h8329 (Nat.lt_succ_iff.mp h8349) he
  rcases Nat.lt_or_ge n 8369 with h8369 | h8369
  · exact exists_block_8349_8368 n h8349 (Nat.lt_succ_iff.mp h8369) he
  rcases Nat.lt_or_ge n 8389 with h8389 | h8389
  · exact exists_block_8369_8388 n h8369 (Nat.lt_succ_iff.mp h8389) he
  rcases Nat.lt_or_ge n 8409 with h8409 | h8409
  · exact exists_block_8389_8408 n h8389 (Nat.lt_succ_iff.mp h8409) he
  rcases Nat.lt_or_ge n 8429 with h8429 | h8429
  · exact exists_block_8409_8428 n h8409 (Nat.lt_succ_iff.mp h8429) he
  rcases Nat.lt_or_ge n 8449 with h8449 | h8449
  · exact exists_block_8429_8448 n h8429 (Nat.lt_succ_iff.mp h8449) he
  exact exists_block_8449_8468 n h8449 hN he

def H1 : Prop :=
  ∀ n : ℕ, 8168 < n → n ≤ 8468 → Even n → ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (n : ℤ) + 44

def H2 : Prop :=
  ∀ n : ℕ, 8468 < n → Even n → ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (n : ℤ) + 44

theorem H1_holds : H1 := by
  intro n hn hN he
  exact exists_of_range n hn hN he

theorem main : H1 → H2 → OMA.R_OeisA255916_conjecture_1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 n hn he
  rcases Nat.lt_or_ge 8468 n with h | h
  · exact h2 n h he
  · exact h1 n hn h he

end OMA.R_OeisA255916_conjecture_1_R1_H1_R1_H2_R1_H1_R1
