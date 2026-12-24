import OMAReductions.R_OeisA255916_conjecture_1_R1_H1_R1_H2_R1
import Mathlib

/-
  Every odd n with 8169 ≤ n ≤ 8468 satisfies OeisA255916.H2.
  The leftover is every odd n > 8468.
-/

namespace OMA.R_OeisA255916_conjecture_1_R1_H1_R1_H2_R1_H2_R1

private theorem exists_8169 (_ : Odd 8169) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8169 : ℤ) + 44 :=
  ⟨8, -52, 46, by norm_num⟩
private theorem exists_8170 (ho : Odd 8170) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8170 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8171 (_ : Odd 8171) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8171 : ℤ) + 44 :=
  ⟨68, -51, 4, by norm_num⟩
private theorem exists_8172 (ho : Odd 8172) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8172 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8173 (_ : Odd 8173) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8173 : ℤ) + 44 :=
  ⟨31, -52, 30, by norm_num⟩
private theorem exists_8174 (ho : Odd 8174) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8174 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8175 (_ : Odd 8175) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8175 : ℤ) + 44 :=
  ⟨11, -52, 46, by norm_num⟩
private theorem exists_8176 (ho : Odd 8176) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8176 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8177 (_ : Odd 8177) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8177 : ℤ) + 44 :=
  ⟨16, -50, 102, by norm_num⟩
private theorem exists_8178 (ho : Odd 8178) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8178 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8179 (_ : Odd 8179) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8179 : ℤ) + 44 :=
  ⟨6, -51, 81, by norm_num⟩
private theorem exists_8180 (ho : Odd 8180) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8180 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8181 (_ : Odd 8181) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8181 : ℤ) + 44 :=
  ⟨41, -52, 4, by norm_num⟩
private theorem exists_8182 (ho : Odd 8182) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8182 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8183 (_ : Odd 8183) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8183 : ℤ) + 44 :=
  ⟨18, -52, 44, by norm_num⟩
private theorem exists_8184 (ho : Odd 8184) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8184 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8185 (_ : Odd 8185) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8185 : ℤ) + 44 :=
  ⟨103, -49, 11, by norm_num⟩
private theorem exists_8186 (ho : Odd 8186) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8186 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8187 (_ : Odd 8187) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8187 : ℤ) + 44 :=
  ⟨36, -52, 25, by norm_num⟩
private theorem exists_8188 (ho : Odd 8188) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8188 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8189 (_ : Odd 8189) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8189 : ℤ) + 44 :=
  ⟨16, -52, 46, by norm_num⟩
private theorem exists_8190 (ho : Odd 8190) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8190 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8191 (_ : Odd 8191) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8191 : ℤ) + 44 :=
  ⟨53, -51, 53, by norm_num⟩
private theorem exists_8192 (ho : Odd 8192) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8192 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8193 (_ : Odd 8193) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8193 : ℤ) + 44 :=
  ⟨13, -51, 81, by norm_num⟩
private theorem exists_8194 (ho : Odd 8194) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8194 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8195 (_ : Odd 8195) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8195 : ℤ) + 44 :=
  ⟨21, -52, 44, by norm_num⟩
private theorem exists_8196 (ho : Odd 8196) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8196 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8197 (_ : Odd 8197) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8197 : ℤ) + 44 :=
  ⟨1, -52, 51, by norm_num⟩
private theorem exists_8198 (ho : Odd 8198) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8198 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8199 (_ : Odd 8199) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8199 : ℤ) + 44 :=
  ⟨41, -52, 16, by norm_num⟩
private theorem exists_8200 (ho : Odd 8200) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8200 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8201 (_ : Odd 8201) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8201 : ℤ) + 44 :=
  ⟨6, -52, 51, by norm_num⟩
private theorem exists_8202 (ho : Odd 8202) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8202 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8203 (_ : Odd 8203) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8203 : ℤ) + 44 :=
  ⟨43, -52, 9, by norm_num⟩
private theorem exists_8204 (ho : Odd 8204) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8204 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8205 (_ : Odd 8205) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8205 : ℤ) + 44 :=
  ⟨23, -50, 102, by norm_num⟩
private theorem exists_8206 (ho : Odd 8206) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8206 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8207 (_ : Odd 8207) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8207 : ℤ) + 44 :=
  ⟨31, -52, 37, by norm_num⟩
private theorem exists_8208 (ho : Odd 8208) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8208 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8209 (_ : Odd 8209) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8209 : ℤ) + 44 :=
  ⟨18, -51, 81, by norm_num⟩
private theorem exists_8210 (ho : Odd 8210) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8210 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8211 (_ : Odd 8211) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8211 : ℤ) + 44 :=
  ⟨46, -48, 128, by norm_num⟩
private theorem exists_8212 (ho : Odd 8212) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8212 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8213 (_ : Odd 8213) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8213 : ℤ) + 44 :=
  ⟨3, -52, 53, by norm_num⟩
private theorem exists_8214 (ho : Odd 8214) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8214 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8215 (_ : Odd 8215) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8215 : ℤ) + 44 :=
  ⟨13, -52, 51, by norm_num⟩
private theorem exists_8216 (ho : Odd 8216) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8216 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8217 (_ : Odd 8217) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8217 : ℤ) + 44 :=
  ⟨23, -52, 46, by norm_num⟩
private theorem exists_8218 (ho : Odd 8218) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8218 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8219 (_ : Odd 8219) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8219 : ℤ) + 44 :=
  ⟨8, -52, 53, by norm_num⟩
private theorem exists_8220 (ho : Odd 8220) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8220 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8221 (_ : Odd 8221) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8221 : ℤ) + 44 :=
  ⟨43, -52, 18, by norm_num⟩
private theorem exists_8222 (ho : Odd 8222) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8222 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8223 (_ : Odd 8223) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8223 : ℤ) + 44 :=
  ⟨46, -51, 65, by norm_num⟩
private theorem exists_8224 (ho : Odd 8224) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8224 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8225 (_ : Odd 8225) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8225 : ℤ) + 44 :=
  ⟨11, -52, 53, by norm_num⟩
private theorem exists_8226 (ho : Odd 8226) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8226 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8227 (_ : Odd 8227) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8227 : ℤ) + 44 :=
  ⟨51, -51, 60, by norm_num⟩
private theorem exists_8228 (ho : Odd 8228) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8228 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8229 (_ : Odd 8229) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8229 : ℤ) + 44 :=
  ⟨6, -50, 107, by norm_num⟩
private theorem exists_8230 (ho : Odd 8230) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8230 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8231 (_ : Odd 8231) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8231 : ℤ) + 44 :=
  ⟨18, -52, 51, by norm_num⟩
private theorem exists_8232 (ho : Odd 8232) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8232 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8233 (_ : Odd 8233) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8233 : ℤ) + 44 :=
  ⟨46, -52, 11, by norm_num⟩
private theorem exists_8234 (ho : Odd 8234) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8234 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8235 (_ : Odd 8235) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8235 : ℤ) + 44 :=
  ⟨1, -51, 86, by norm_num⟩
private theorem exists_8236 (ho : Odd 8236) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8236 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8237 (_ : Odd 8237) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8237 : ℤ) + 44 :=
  ⟨91, -50, 2, by norm_num⟩
private theorem exists_8238 (ho : Odd 8238) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8238 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8239 (_ : Odd 8239) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8239 : ℤ) + 44 :=
  ⟨16, -52, 53, by norm_num⟩
private theorem exists_8240 (ho : Odd 8240) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8240 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8241 (_ : Odd 8241) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8241 : ℤ) + 44 :=
  ⟨36, -52, 37, by norm_num⟩
private theorem exists_8242 (ho : Odd 8242) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8242 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8243 (_ : Odd 8243) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8243 : ℤ) + 44 :=
  ⟨21, -52, 51, by norm_num⟩
private theorem exists_8244 (ho : Odd 8244) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8244 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8245 (_ : Odd 8245) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8245 : ℤ) + 44 :=
  ⟨26, -51, 81, by norm_num⟩
private theorem exists_8246 (ho : Odd 8246) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8246 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8247 (_ : Odd 8247) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8247 : ℤ) + 44 :=
  ⟨58, -51, 53, by norm_num⟩
private theorem exists_8248 (ho : Odd 8248) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8248 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8249 (_ : Odd 8249) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8249 : ℤ) + 44 :=
  ⟨48, -52, 9, by norm_num⟩
private theorem exists_8250 (ho : Odd 8250) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8250 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8251 (_ : Odd 8251) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8251 : ℤ) + 44 :=
  ⟨31, -51, 79, by norm_num⟩
private theorem exists_8252 (ho : Odd 8252) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8252 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8253 (_ : Odd 8253) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8253 : ℤ) + 44 :=
  ⟨3, -52, 58, by norm_num⟩
private theorem exists_8254 (ho : Odd 8254) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8254 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8255 (_ : Odd 8255) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8255 : ℤ) + 44 :=
  ⟨41, -52, 32, by norm_num⟩
private theorem exists_8256 (ho : Odd 8256) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8256 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8257 (_ : Odd 8257) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8257 : ℤ) + 44 :=
  ⟨3, -50, 109, by norm_num⟩
private theorem exists_8258 (ho : Odd 8258) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8258 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8259 (_ : Odd 8259) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8259 : ℤ) + 44 :=
  ⟨8, -52, 58, by norm_num⟩
private theorem exists_8260 (ho : Odd 8260) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8260 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8261 (_ : Odd 8261) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8261 : ℤ) + 44 :=
  ⟨31, -52, 46, by norm_num⟩
private theorem exists_8262 (ho : Odd 8262) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8262 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8263 (_ : Odd 8263) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8263 : ℤ) + 44 :=
  ⟨43, -52, 30, by norm_num⟩
private theorem exists_8264 (ho : Odd 8264) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8264 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8265 (_ : Odd 8265) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8265 : ℤ) + 44 :=
  ⟨11, -52, 58, by norm_num⟩
private theorem exists_8266 (ho : Odd 8266) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8266 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8267 (_ : Odd 8267) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8267 : ℤ) + 44 :=
  ⟨23, -52, 53, by norm_num⟩
private theorem exists_8268 (ho : Odd 8268) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8268 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8269 (_ : Odd 8269) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8269 : ℤ) + 44 :=
  ⟨1, -52, 60, by norm_num⟩
private theorem exists_8270 (ho : Odd 8270) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8270 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8271 (_ : Odd 8271) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8271 : ℤ) + 44 :=
  ⟨21, -50, 107, by norm_num⟩
private theorem exists_8272 (ho : Odd 8272) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8272 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8273 (_ : Odd 8273) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8273 : ℤ) + 44 :=
  ⟨6, -52, 60, by norm_num⟩
private theorem exists_8274 (ho : Odd 8274) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8274 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8275 (_ : Odd 8275) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8275 : ℤ) + 44 :=
  ⟨93, -50, 4, by norm_num⟩
private theorem exists_8276 (ho : Odd 8276) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8276 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8277 (_ : Odd 8277) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8277 : ℤ) + 44 :=
  ⟨63, -50, 81, by norm_num⟩
private theorem exists_8278 (ho : Odd 8278) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8278 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8279 (_ : Odd 8279) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8279 : ℤ) + 44 :=
  ⟨16, -52, 58, by norm_num⟩
private theorem exists_8280 (ho : Odd 8280) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8280 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8281 (_ : Odd 8281) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8281 : ℤ) + 44 :=
  ⟨21, -51, 86, by norm_num⟩
private theorem exists_8282 (ho : Odd 8282) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8282 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8283 (_ : Odd 8283) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8283 : ℤ) + 44 :=
  ⟨61, -51, 53, by norm_num⟩
private theorem exists_8284 (ho : Odd 8284) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8284 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8285 (_ : Odd 8285) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8285 : ℤ) + 44 :=
  ⟨36, -51, 79, by norm_num⟩
private theorem exists_8286 (ho : Odd 8286) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8286 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8287 (_ : Odd 8287) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8287 : ℤ) + 44 :=
  ⟨13, -52, 60, by norm_num⟩
private theorem exists_8288 (ho : Odd 8288) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8288 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8289 (_ : Odd 8289) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8289 : ℤ) + 44 :=
  ⟨48, -52, 25, by norm_num⟩
private theorem exists_8290 (ho : Odd 8290) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8290 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8291 (_ : Odd 8291) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8291 : ℤ) + 44 :=
  ⟨41, -52, 39, by norm_num⟩
private theorem exists_8292 (ho : Odd 8292) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8292 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8293 (_ : Odd 8293) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8293 : ℤ) + 44 :=
  ⟨28, -52, 53, by norm_num⟩
private theorem exists_8294 (ho : Odd 8294) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8294 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8295 (_ : Odd 8295) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8295 : ℤ) + 44 :=
  ⟨36, -52, 46, by norm_num⟩
private theorem exists_8296 (ho : Odd 8296) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8296 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8297 (_ : Odd 8297) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8297 : ℤ) + 44 :=
  ⟨38, -52, 44, by norm_num⟩
private theorem exists_8298 (ho : Odd 8298) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8298 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8299 (_ : Odd 8299) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8299 : ℤ) + 44 :=
  ⟨46, -52, 32, by norm_num⟩
private theorem exists_8300 (ho : Odd 8300) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8300 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8301 (_ : Odd 8301) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8301 : ℤ) + 44 :=
  ⟨58, -50, 88, by norm_num⟩
private theorem exists_8302 (ho : Odd 8302) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8302 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8303 (_ : Odd 8303) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8303 : ℤ) + 44 :=
  ⟨18, -52, 60, by norm_num⟩
private theorem exists_8304 (ho : Odd 8304) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8304 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8305 (_ : Odd 8305) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8305 : ℤ) + 44 :=
  ⟨26, -51, 86, by norm_num⟩
private theorem exists_8306 (ho : Odd 8306) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8306 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8307 (_ : Odd 8307) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8307 : ℤ) + 44 :=
  ⟨23, -52, 58, by norm_num⟩
private theorem exists_8308 (ho : Odd 8308) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8308 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8309 (_ : Odd 8309) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8309 : ℤ) + 44 :=
  ⟨33, -52, 51, by norm_num⟩
private theorem exists_8310 (ho : Odd 8310) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8310 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8311 (_ : Odd 8311) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8311 : ℤ) + 44 :=
  ⟨31, -52, 53, by norm_num⟩
private theorem exists_8312 (ho : Odd 8312) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8312 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8313 (_ : Odd 8313) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8313 : ℤ) + 44 :=
  ⟨53, -52, 16, by norm_num⟩
private theorem exists_8314 (ho : Odd 8314) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8314 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8315 (_ : Odd 8315) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8315 : ℤ) + 44 :=
  ⟨3, -52, 65, by norm_num⟩
private theorem exists_8316 (ho : Odd 8316) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8316 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8317 (_ : Odd 8317) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8317 : ℤ) + 44 :=
  ⟨78, -51, 2, by norm_num⟩
private theorem exists_8318 (ho : Odd 8318) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8318 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8319 (_ : Odd 8319) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8319 : ℤ) + 44 :=
  ⟨51, -52, 25, by norm_num⟩
private theorem exists_8320 (ho : Odd 8320) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8320 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8321 (_ : Odd 8321) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8321 : ℤ) + 44 :=
  ⟨1, -53, 2, by norm_num⟩
private theorem exists_8322 (ho : Odd 8322) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8322 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8323 (_ : Odd 8323) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8323 : ℤ) + 44 :=
  ⟨3, -53, 4, by norm_num⟩
private theorem exists_8324 (ho : Odd 8324) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8324 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8325 (_ : Odd 8325) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8325 : ℤ) + 44 :=
  ⟨6, -53, 2, by norm_num⟩
private theorem exists_8326 (ho : Odd 8326) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8326 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8327 (_ : Odd 8327) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8327 : ℤ) + 44 :=
  ⟨1, -53, 9, by norm_num⟩
private theorem exists_8328 (ho : Odd 8328) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8328 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8329 (_ : Odd 8329) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8329 : ℤ) + 44 :=
  ⟨8, -53, 4, by norm_num⟩
private theorem exists_8330 (ho : Odd 8330) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8330 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8331 (_ : Odd 8331) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8331 : ℤ) + 44 :=
  ⟨3, -53, 11, by norm_num⟩
private theorem exists_8332 (ho : Odd 8332) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8332 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8333 (_ : Odd 8333) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8333 : ℤ) + 44 :=
  ⟨1, -52, 67, by norm_num⟩
private theorem exists_8334 (ho : Odd 8334) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8334 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8335 (_ : Odd 8335) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8335 : ℤ) + 44 :=
  ⟨11, -53, 4, by norm_num⟩
private theorem exists_8336 (ho : Odd 8336) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8336 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8337 (_ : Odd 8337) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8337 : ℤ) + 44 :=
  ⟨8, -53, 11, by norm_num⟩
private theorem exists_8338 (ho : Odd 8338) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8338 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8339 (_ : Odd 8339) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8339 : ℤ) + 44 :=
  ⟨13, -53, 2, by norm_num⟩
private theorem exists_8340 (ho : Odd 8340) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8340 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8341 (_ : Odd 8341) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8341 : ℤ) + 44 :=
  ⟨3, -53, 16, by norm_num⟩
private theorem exists_8342 (ho : Odd 8342) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8342 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8343 (_ : Odd 8343) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8343 : ℤ) + 44 :=
  ⟨11, -53, 11, by norm_num⟩
private theorem exists_8344 (ho : Odd 8344) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8344 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8345 (_ : Odd 8345) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8345 : ℤ) + 44 :=
  ⟨1, -53, 18, by norm_num⟩
private theorem exists_8346 (ho : Odd 8346) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8346 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8347 (_ : Odd 8347) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8347 : ℤ) + 44 :=
  ⟨8, -53, 16, by norm_num⟩
private theorem exists_8348 (ho : Odd 8348) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8348 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8349 (_ : Odd 8349) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8349 : ℤ) + 44 :=
  ⟨6, -53, 18, by norm_num⟩
private theorem exists_8350 (ho : Odd 8350) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8350 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8351 (_ : Odd 8351) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8351 : ℤ) + 44 :=
  ⟨13, -52, 67, by norm_num⟩
private theorem exists_8352 (ho : Odd 8352) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8352 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8353 (_ : Odd 8353) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8353 : ℤ) + 44 :=
  ⟨11, -53, 16, by norm_num⟩
private theorem exists_8354 (ho : Odd 8354) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8354 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8355 (_ : Odd 8355) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8355 : ℤ) + 44 :=
  ⟨18, -53, 2, by norm_num⟩
private theorem exists_8356 (ho : Odd 8356) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8356 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8357 (_ : Odd 8357) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8357 : ℤ) + 44 :=
  ⟨16, -53, 11, by norm_num⟩
private theorem exists_8358 (ho : Odd 8358) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8358 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8359 (_ : Odd 8359) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8359 : ℤ) + 44 :=
  ⟨58, -52, 11, by norm_num⟩
private theorem exists_8360 (ho : Odd 8360) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8360 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8361 (_ : Odd 8361) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8361 : ℤ) + 44 :=
  ⟨3, -53, 23, by norm_num⟩
private theorem exists_8362 (ho : Odd 8362) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8362 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8363 (_ : Odd 8363) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8363 : ℤ) + 44 :=
  ⟨13, -53, 18, by norm_num⟩
private theorem exists_8364 (ho : Odd 8364) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8364 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8365 (_ : Odd 8365) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8365 : ℤ) + 44 :=
  ⟨46, -52, 44, by norm_num⟩
private theorem exists_8366 (ho : Odd 8366) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8366 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8367 (_ : Odd 8367) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8367 : ℤ) + 44 :=
  ⟨1, -53, 25, by norm_num⟩
private theorem exists_8368 (ho : Odd 8368) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8368 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8369 (_ : Odd 8369) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8369 : ℤ) + 44 :=
  ⟨23, -52, 65, by norm_num⟩
private theorem exists_8370 (ho : Odd 8370) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8370 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8371 (_ : Odd 8371) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8371 : ℤ) + 44 :=
  ⟨6, -53, 25, by norm_num⟩
private theorem exists_8372 (ho : Odd 8372) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8372 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8373 (_ : Odd 8373) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8373 : ℤ) + 44 :=
  ⟨11, -53, 23, by norm_num⟩
private theorem exists_8374 (ho : Odd 8374) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8374 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8375 (_ : Odd 8375) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8375 : ℤ) + 44 :=
  ⟨46, -49, 121, by norm_num⟩
private theorem exists_8376 (ho : Odd 8376) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8376 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8377 (_ : Odd 8377) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8377 : ℤ) + 44 :=
  ⟨23, -53, 4, by norm_num⟩
private theorem exists_8378 (ho : Odd 8378) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8378 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8379 (_ : Odd 8379) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8379 : ℤ) + 44 :=
  ⟨18, -53, 18, by norm_num⟩
private theorem exists_8380 (ho : Odd 8380) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8380 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8381 (_ : Odd 8381) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8381 : ℤ) + 44 :=
  ⟨33, -52, 60, by norm_num⟩
private theorem exists_8382 (ho : Odd 8382) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8382 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8383 (_ : Odd 8383) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8383 : ℤ) + 44 :=
  ⟨1, -52, 72, by norm_num⟩
private theorem exists_8384 (ho : Odd 8384) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8384 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8385 (_ : Odd 8385) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8385 : ℤ) + 44 :=
  ⟨13, -53, 25, by norm_num⟩
private theorem exists_8386 (ho : Odd 8386) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8386 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8387 (_ : Odd 8387) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8387 : ℤ) + 44 :=
  ⟨1, -53, 30, by norm_num⟩
private theorem exists_8388 (ho : Odd 8388) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8388 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8389 (_ : Odd 8389) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8389 : ℤ) + 44 :=
  ⟨58, -52, 23, by norm_num⟩
private theorem exists_8390 (ho : Odd 8390) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8390 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8391 (_ : Odd 8391) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8391 : ℤ) + 44 :=
  ⟨6, -53, 30, by norm_num⟩
private theorem exists_8392 (ho : Odd 8392) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8392 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8393 (_ : Odd 8393) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8393 : ℤ) + 44 :=
  ⟨56, -52, 30, by norm_num⟩
private theorem exists_8394 (ho : Odd 8394) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8394 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8395 (_ : Odd 8395) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8395 : ℤ) + 44 :=
  ⟨23, -53, 16, by norm_num⟩
private theorem exists_8396 (ho : Odd 8396) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8396 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8397 (_ : Odd 8397) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8397 : ℤ) + 44 :=
  ⟨3, -53, 32, by norm_num⟩
private theorem exists_8398 (ho : Odd 8398) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8398 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8399 (_ : Odd 8399) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8399 : ℤ) + 44 :=
  ⟨83, -51, 4, by norm_num⟩
private theorem exists_8400 (ho : Odd 8400) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8400 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8401 (_ : Odd 8401) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8401 : ℤ) + 44 :=
  ⟨18, -53, 25, by norm_num⟩
private theorem exists_8402 (ho : Odd 8402) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8402 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8403 (_ : Odd 8403) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8403 : ℤ) + 44 :=
  ⟨8, -53, 32, by norm_num⟩
private theorem exists_8404 (ho : Odd 8404) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8404 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8405 (_ : Odd 8405) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8405 : ℤ) + 44 :=
  ⟨13, -53, 30, by norm_num⟩
private theorem exists_8406 (ho : Odd 8406) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8406 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8407 (_ : Odd 8407) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8407 : ℤ) + 44 :=
  ⟨23, -51, 95, by norm_num⟩
private theorem exists_8408 (ho : Odd 8408) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8408 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8409 (_ : Odd 8409) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8409 : ℤ) + 44 :=
  ⟨11, -53, 32, by norm_num⟩
private theorem exists_8410 (ho : Odd 8410) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8410 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8411 (_ : Odd 8411) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8411 : ℤ) + 44 :=
  ⟨28, -53, 11, by norm_num⟩
private theorem exists_8412 (ho : Odd 8412) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8412 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8413 (_ : Odd 8413) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8413 : ℤ) + 44 :=
  ⟨21, -53, 25, by norm_num⟩
private theorem exists_8414 (ho : Odd 8414) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8414 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8415 (_ : Odd 8415) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8415 : ℤ) + 44 :=
  ⟨23, -53, 23, by norm_num⟩
private theorem exists_8416 (ho : Odd 8416) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8416 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8417 (_ : Odd 8417) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8417 : ℤ) + 44 :=
  ⟨11, -52, 74, by norm_num⟩
private theorem exists_8418 (ho : Odd 8418) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8418 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8419 (_ : Odd 8419) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8419 : ℤ) + 44 :=
  ⟨61, -49, 114, by norm_num⟩
private theorem exists_8420 (ho : Odd 8420) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8420 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8421 (_ : Odd 8421) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8421 : ℤ) + 44 :=
  ⟨1, -53, 37, by norm_num⟩
private theorem exists_8422 (ho : Odd 8422) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8422 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8423 (_ : Odd 8423) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8423 : ℤ) + 44 :=
  ⟨16, -53, 32, by norm_num⟩
private theorem exists_8424 (ho : Odd 8424) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8424 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8425 (_ : Odd 8425) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8425 : ℤ) + 44 :=
  ⟨6, -53, 37, by norm_num⟩
private theorem exists_8426 (ho : Odd 8426) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8426 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8427 (_ : Odd 8427) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8427 : ℤ) + 44 :=
  ⟨51, -52, 46, by norm_num⟩
private theorem exists_8428 (ho : Odd 8428) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8428 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8429 (_ : Odd 8429) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8429 : ℤ) + 44 :=
  ⟨31, -53, 11, by norm_num⟩
private theorem exists_8430 (ho : Odd 8430) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8430 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8431 (_ : Odd 8431) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8431 : ℤ) + 44 :=
  ⟨16, -52, 74, by norm_num⟩
private theorem exists_8432 (ho : Odd 8432) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8432 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8433 (_ : Odd 8433) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8433 : ℤ) + 44 :=
  ⟨3, -53, 39, by norm_num⟩
private theorem exists_8434 (ho : Odd 8434) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8434 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8435 (_ : Odd 8435) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8435 : ℤ) + 44 :=
  ⟨53, -52, 44, by norm_num⟩
private theorem exists_8436 (ho : Odd 8436) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8436 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8437 (_ : Odd 8437) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8437 : ℤ) + 44 :=
  ⟨26, -53, 25, by norm_num⟩
private theorem exists_8438 (ho : Odd 8438) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8438 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8439 (_ : Odd 8439) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8439 : ℤ) + 44 :=
  ⟨8, -53, 39, by norm_num⟩
private theorem exists_8440 (ho : Odd 8440) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8440 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8441 (_ : Odd 8441) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8441 : ℤ) + 44 :=
  ⟨28, -53, 23, by norm_num⟩
private theorem exists_8442 (ho : Odd 8442) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8442 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8443 (_ : Odd 8443) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8443 : ℤ) + 44 :=
  ⟨16, -49, 135, by norm_num⟩
private theorem exists_8444 (ho : Odd 8444) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8444 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8445 (_ : Odd 8445) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8445 : ℤ) + 44 :=
  ⟨11, -53, 39, by norm_num⟩
private theorem exists_8446 (ho : Odd 8446) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8446 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8447 (_ : Odd 8447) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8447 : ℤ) + 44 :=
  ⟨36, -52, 65, by norm_num⟩
private theorem exists_8448 (ho : Odd 8448) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8448 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8449 (_ : Odd 8449) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8449 : ℤ) + 44 :=
  ⟨16, -51, 100, by norm_num⟩
private theorem exists_8450 (ho : Odd 8450) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8450 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8451 (_ : Odd 8451) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8451 : ℤ) + 44 :=
  ⟨23, -53, 32, by norm_num⟩
private theorem exists_8452 (ho : Odd 8452) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8452 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8453 (_ : Odd 8453) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8453 : ℤ) + 44 :=
  ⟨26, -52, 72, by norm_num⟩
private theorem exists_8454 (ho : Odd 8454) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8454 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8455 (_ : Odd 8455) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8455 : ℤ) + 44 :=
  ⟨18, -53, 37, by norm_num⟩
private theorem exists_8456 (ho : Odd 8456) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8456 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8457 (_ : Odd 8457) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8457 : ℤ) + 44 :=
  ⟨26, -53, 30, by norm_num⟩
private theorem exists_8458 (ho : Odd 8458) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8458 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8459 (_ : Odd 8459) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8459 : ℤ) + 44 :=
  ⟨16, -53, 39, by norm_num⟩
private theorem exists_8460 (ho : Odd 8460) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8460 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8461 (_ : Odd 8461) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8461 : ℤ) + 44 :=
  ⟨58, -52, 39, by norm_num⟩
private theorem exists_8462 (ho : Odd 8462) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8462 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8463 (_ : Odd 8463) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8463 : ℤ) + 44 :=
  ⟨3, -53, 44, by norm_num⟩
private theorem exists_8464 (ho : Odd 8464) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8464 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8465 (_ : Odd 8465) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8465 : ℤ) + 44 :=
  ⟨81, -51, 37, by norm_num⟩
private theorem exists_8466 (ho : Odd 8466) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8466 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_8467 (_ : Odd 8467) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8467 : ℤ) + 44 :=
  ⟨21, -53, 37, by norm_num⟩
private theorem exists_8468 (ho : Odd 8468) : ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (8468 : ℤ) + 44 :=
  absurd ho (by decide)
private theorem exists_block_8169_8188 (n : ℕ) (hlo : 8169 ≤ n) (hhi : n ≤ 8188) (ho : Odd n) :
    ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (n : ℤ) + 44 := by
  interval_cases n
  · exact exists_8169 ho
  · exact exists_8170 ho
  · exact exists_8171 ho
  · exact exists_8172 ho
  · exact exists_8173 ho
  · exact exists_8174 ho
  · exact exists_8175 ho
  · exact exists_8176 ho
  · exact exists_8177 ho
  · exact exists_8178 ho
  · exact exists_8179 ho
  · exact exists_8180 ho
  · exact exists_8181 ho
  · exact exists_8182 ho
  · exact exists_8183 ho
  · exact exists_8184 ho
  · exact exists_8185 ho
  · exact exists_8186 ho
  · exact exists_8187 ho
  · exact exists_8188 ho
private theorem exists_block_8189_8208 (n : ℕ) (hlo : 8189 ≤ n) (hhi : n ≤ 8208) (ho : Odd n) :
    ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (n : ℤ) + 44 := by
  interval_cases n
  · exact exists_8189 ho
  · exact exists_8190 ho
  · exact exists_8191 ho
  · exact exists_8192 ho
  · exact exists_8193 ho
  · exact exists_8194 ho
  · exact exists_8195 ho
  · exact exists_8196 ho
  · exact exists_8197 ho
  · exact exists_8198 ho
  · exact exists_8199 ho
  · exact exists_8200 ho
  · exact exists_8201 ho
  · exact exists_8202 ho
  · exact exists_8203 ho
  · exact exists_8204 ho
  · exact exists_8205 ho
  · exact exists_8206 ho
  · exact exists_8207 ho
  · exact exists_8208 ho
private theorem exists_block_8209_8228 (n : ℕ) (hlo : 8209 ≤ n) (hhi : n ≤ 8228) (ho : Odd n) :
    ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (n : ℤ) + 44 := by
  interval_cases n
  · exact exists_8209 ho
  · exact exists_8210 ho
  · exact exists_8211 ho
  · exact exists_8212 ho
  · exact exists_8213 ho
  · exact exists_8214 ho
  · exact exists_8215 ho
  · exact exists_8216 ho
  · exact exists_8217 ho
  · exact exists_8218 ho
  · exact exists_8219 ho
  · exact exists_8220 ho
  · exact exists_8221 ho
  · exact exists_8222 ho
  · exact exists_8223 ho
  · exact exists_8224 ho
  · exact exists_8225 ho
  · exact exists_8226 ho
  · exact exists_8227 ho
  · exact exists_8228 ho
private theorem exists_block_8229_8248 (n : ℕ) (hlo : 8229 ≤ n) (hhi : n ≤ 8248) (ho : Odd n) :
    ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (n : ℤ) + 44 := by
  interval_cases n
  · exact exists_8229 ho
  · exact exists_8230 ho
  · exact exists_8231 ho
  · exact exists_8232 ho
  · exact exists_8233 ho
  · exact exists_8234 ho
  · exact exists_8235 ho
  · exact exists_8236 ho
  · exact exists_8237 ho
  · exact exists_8238 ho
  · exact exists_8239 ho
  · exact exists_8240 ho
  · exact exists_8241 ho
  · exact exists_8242 ho
  · exact exists_8243 ho
  · exact exists_8244 ho
  · exact exists_8245 ho
  · exact exists_8246 ho
  · exact exists_8247 ho
  · exact exists_8248 ho
private theorem exists_block_8249_8268 (n : ℕ) (hlo : 8249 ≤ n) (hhi : n ≤ 8268) (ho : Odd n) :
    ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (n : ℤ) + 44 := by
  interval_cases n
  · exact exists_8249 ho
  · exact exists_8250 ho
  · exact exists_8251 ho
  · exact exists_8252 ho
  · exact exists_8253 ho
  · exact exists_8254 ho
  · exact exists_8255 ho
  · exact exists_8256 ho
  · exact exists_8257 ho
  · exact exists_8258 ho
  · exact exists_8259 ho
  · exact exists_8260 ho
  · exact exists_8261 ho
  · exact exists_8262 ho
  · exact exists_8263 ho
  · exact exists_8264 ho
  · exact exists_8265 ho
  · exact exists_8266 ho
  · exact exists_8267 ho
  · exact exists_8268 ho
private theorem exists_block_8269_8288 (n : ℕ) (hlo : 8269 ≤ n) (hhi : n ≤ 8288) (ho : Odd n) :
    ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (n : ℤ) + 44 := by
  interval_cases n
  · exact exists_8269 ho
  · exact exists_8270 ho
  · exact exists_8271 ho
  · exact exists_8272 ho
  · exact exists_8273 ho
  · exact exists_8274 ho
  · exact exists_8275 ho
  · exact exists_8276 ho
  · exact exists_8277 ho
  · exact exists_8278 ho
  · exact exists_8279 ho
  · exact exists_8280 ho
  · exact exists_8281 ho
  · exact exists_8282 ho
  · exact exists_8283 ho
  · exact exists_8284 ho
  · exact exists_8285 ho
  · exact exists_8286 ho
  · exact exists_8287 ho
  · exact exists_8288 ho
private theorem exists_block_8289_8308 (n : ℕ) (hlo : 8289 ≤ n) (hhi : n ≤ 8308) (ho : Odd n) :
    ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (n : ℤ) + 44 := by
  interval_cases n
  · exact exists_8289 ho
  · exact exists_8290 ho
  · exact exists_8291 ho
  · exact exists_8292 ho
  · exact exists_8293 ho
  · exact exists_8294 ho
  · exact exists_8295 ho
  · exact exists_8296 ho
  · exact exists_8297 ho
  · exact exists_8298 ho
  · exact exists_8299 ho
  · exact exists_8300 ho
  · exact exists_8301 ho
  · exact exists_8302 ho
  · exact exists_8303 ho
  · exact exists_8304 ho
  · exact exists_8305 ho
  · exact exists_8306 ho
  · exact exists_8307 ho
  · exact exists_8308 ho
private theorem exists_block_8309_8328 (n : ℕ) (hlo : 8309 ≤ n) (hhi : n ≤ 8328) (ho : Odd n) :
    ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (n : ℤ) + 44 := by
  interval_cases n
  · exact exists_8309 ho
  · exact exists_8310 ho
  · exact exists_8311 ho
  · exact exists_8312 ho
  · exact exists_8313 ho
  · exact exists_8314 ho
  · exact exists_8315 ho
  · exact exists_8316 ho
  · exact exists_8317 ho
  · exact exists_8318 ho
  · exact exists_8319 ho
  · exact exists_8320 ho
  · exact exists_8321 ho
  · exact exists_8322 ho
  · exact exists_8323 ho
  · exact exists_8324 ho
  · exact exists_8325 ho
  · exact exists_8326 ho
  · exact exists_8327 ho
  · exact exists_8328 ho
private theorem exists_block_8329_8348 (n : ℕ) (hlo : 8329 ≤ n) (hhi : n ≤ 8348) (ho : Odd n) :
    ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (n : ℤ) + 44 := by
  interval_cases n
  · exact exists_8329 ho
  · exact exists_8330 ho
  · exact exists_8331 ho
  · exact exists_8332 ho
  · exact exists_8333 ho
  · exact exists_8334 ho
  · exact exists_8335 ho
  · exact exists_8336 ho
  · exact exists_8337 ho
  · exact exists_8338 ho
  · exact exists_8339 ho
  · exact exists_8340 ho
  · exact exists_8341 ho
  · exact exists_8342 ho
  · exact exists_8343 ho
  · exact exists_8344 ho
  · exact exists_8345 ho
  · exact exists_8346 ho
  · exact exists_8347 ho
  · exact exists_8348 ho
private theorem exists_block_8349_8368 (n : ℕ) (hlo : 8349 ≤ n) (hhi : n ≤ 8368) (ho : Odd n) :
    ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (n : ℤ) + 44 := by
  interval_cases n
  · exact exists_8349 ho
  · exact exists_8350 ho
  · exact exists_8351 ho
  · exact exists_8352 ho
  · exact exists_8353 ho
  · exact exists_8354 ho
  · exact exists_8355 ho
  · exact exists_8356 ho
  · exact exists_8357 ho
  · exact exists_8358 ho
  · exact exists_8359 ho
  · exact exists_8360 ho
  · exact exists_8361 ho
  · exact exists_8362 ho
  · exact exists_8363 ho
  · exact exists_8364 ho
  · exact exists_8365 ho
  · exact exists_8366 ho
  · exact exists_8367 ho
  · exact exists_8368 ho
private theorem exists_block_8369_8388 (n : ℕ) (hlo : 8369 ≤ n) (hhi : n ≤ 8388) (ho : Odd n) :
    ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (n : ℤ) + 44 := by
  interval_cases n
  · exact exists_8369 ho
  · exact exists_8370 ho
  · exact exists_8371 ho
  · exact exists_8372 ho
  · exact exists_8373 ho
  · exact exists_8374 ho
  · exact exists_8375 ho
  · exact exists_8376 ho
  · exact exists_8377 ho
  · exact exists_8378 ho
  · exact exists_8379 ho
  · exact exists_8380 ho
  · exact exists_8381 ho
  · exact exists_8382 ho
  · exact exists_8383 ho
  · exact exists_8384 ho
  · exact exists_8385 ho
  · exact exists_8386 ho
  · exact exists_8387 ho
  · exact exists_8388 ho
private theorem exists_block_8389_8408 (n : ℕ) (hlo : 8389 ≤ n) (hhi : n ≤ 8408) (ho : Odd n) :
    ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (n : ℤ) + 44 := by
  interval_cases n
  · exact exists_8389 ho
  · exact exists_8390 ho
  · exact exists_8391 ho
  · exact exists_8392 ho
  · exact exists_8393 ho
  · exact exists_8394 ho
  · exact exists_8395 ho
  · exact exists_8396 ho
  · exact exists_8397 ho
  · exact exists_8398 ho
  · exact exists_8399 ho
  · exact exists_8400 ho
  · exact exists_8401 ho
  · exact exists_8402 ho
  · exact exists_8403 ho
  · exact exists_8404 ho
  · exact exists_8405 ho
  · exact exists_8406 ho
  · exact exists_8407 ho
  · exact exists_8408 ho
private theorem exists_block_8409_8428 (n : ℕ) (hlo : 8409 ≤ n) (hhi : n ≤ 8428) (ho : Odd n) :
    ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (n : ℤ) + 44 := by
  interval_cases n
  · exact exists_8409 ho
  · exact exists_8410 ho
  · exact exists_8411 ho
  · exact exists_8412 ho
  · exact exists_8413 ho
  · exact exists_8414 ho
  · exact exists_8415 ho
  · exact exists_8416 ho
  · exact exists_8417 ho
  · exact exists_8418 ho
  · exact exists_8419 ho
  · exact exists_8420 ho
  · exact exists_8421 ho
  · exact exists_8422 ho
  · exact exists_8423 ho
  · exact exists_8424 ho
  · exact exists_8425 ho
  · exact exists_8426 ho
  · exact exists_8427 ho
  · exact exists_8428 ho
private theorem exists_block_8429_8448 (n : ℕ) (hlo : 8429 ≤ n) (hhi : n ≤ 8448) (ho : Odd n) :
    ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (n : ℤ) + 44 := by
  interval_cases n
  · exact exists_8429 ho
  · exact exists_8430 ho
  · exact exists_8431 ho
  · exact exists_8432 ho
  · exact exists_8433 ho
  · exact exists_8434 ho
  · exact exists_8435 ho
  · exact exists_8436 ho
  · exact exists_8437 ho
  · exact exists_8438 ho
  · exact exists_8439 ho
  · exact exists_8440 ho
  · exact exists_8441 ho
  · exact exists_8442 ho
  · exact exists_8443 ho
  · exact exists_8444 ho
  · exact exists_8445 ho
  · exact exists_8446 ho
  · exact exists_8447 ho
  · exact exists_8448 ho
private theorem exists_block_8449_8468 (n : ℕ) (hlo : 8449 ≤ n) (hhi : n ≤ 8468) (ho : Odd n) :
    ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (n : ℤ) + 44 := by
  interval_cases n
  · exact exists_8449 ho
  · exact exists_8450 ho
  · exact exists_8451 ho
  · exact exists_8452 ho
  · exact exists_8453 ho
  · exact exists_8454 ho
  · exact exists_8455 ho
  · exact exists_8456 ho
  · exact exists_8457 ho
  · exact exists_8458 ho
  · exact exists_8459 ho
  · exact exists_8460 ho
  · exact exists_8461 ho
  · exact exists_8462 ho
  · exact exists_8463 ho
  · exact exists_8464 ho
  · exact exists_8465 ho
  · exact exists_8466 ho
  · exact exists_8467 ho
  · exact exists_8468 ho

private theorem exists_of_range (n : ℕ) (hn : 8168 < n) (hN : n ≤ 8468) (ho : Odd n) :
    ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (n : ℤ) + 44 := by
  rcases Nat.lt_or_ge n 8189 with h8189 | h8189
  · exact exists_block_8169_8188 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h8189) ho
  rcases Nat.lt_or_ge n 8209 with h8209 | h8209
  · exact exists_block_8189_8208 n h8189 (Nat.lt_succ_iff.mp h8209) ho
  rcases Nat.lt_or_ge n 8229 with h8229 | h8229
  · exact exists_block_8209_8228 n h8209 (Nat.lt_succ_iff.mp h8229) ho
  rcases Nat.lt_or_ge n 8249 with h8249 | h8249
  · exact exists_block_8229_8248 n h8229 (Nat.lt_succ_iff.mp h8249) ho
  rcases Nat.lt_or_ge n 8269 with h8269 | h8269
  · exact exists_block_8249_8268 n h8249 (Nat.lt_succ_iff.mp h8269) ho
  rcases Nat.lt_or_ge n 8289 with h8289 | h8289
  · exact exists_block_8269_8288 n h8269 (Nat.lt_succ_iff.mp h8289) ho
  rcases Nat.lt_or_ge n 8309 with h8309 | h8309
  · exact exists_block_8289_8308 n h8289 (Nat.lt_succ_iff.mp h8309) ho
  rcases Nat.lt_or_ge n 8329 with h8329 | h8329
  · exact exists_block_8309_8328 n h8309 (Nat.lt_succ_iff.mp h8329) ho
  rcases Nat.lt_or_ge n 8349 with h8349 | h8349
  · exact exists_block_8329_8348 n h8329 (Nat.lt_succ_iff.mp h8349) ho
  rcases Nat.lt_or_ge n 8369 with h8369 | h8369
  · exact exists_block_8349_8368 n h8349 (Nat.lt_succ_iff.mp h8369) ho
  rcases Nat.lt_or_ge n 8389 with h8389 | h8389
  · exact exists_block_8369_8388 n h8369 (Nat.lt_succ_iff.mp h8389) ho
  rcases Nat.lt_or_ge n 8409 with h8409 | h8409
  · exact exists_block_8389_8408 n h8389 (Nat.lt_succ_iff.mp h8409) ho
  rcases Nat.lt_or_ge n 8429 with h8429 | h8429
  · exact exists_block_8409_8428 n h8409 (Nat.lt_succ_iff.mp h8429) ho
  rcases Nat.lt_or_ge n 8449 with h8449 | h8449
  · exact exists_block_8429_8448 n h8429 (Nat.lt_succ_iff.mp h8449) ho
  exact exists_block_8449_8468 n h8449 hN ho

def H1 : Prop :=
  ∀ n : ℕ, 8168 < n → n ≤ 8468 → Odd n → ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (n : ℤ) + 44

def H2 : Prop :=
  ∀ n : ℕ, 8468 < n → Odd n → ∃ x y z : ℤ, 7 * x * (x + 1) + 210 * y ^ 2 + 140 * y + 5 * z * (z + 1) = 70 * (n : ℤ) + 44

theorem H1_holds : H1 := by
  intro n hn hN ho
  exact exists_of_range n hn hN ho

theorem main : H1 → H2 → OMA.R_OeisA255916_conjecture_1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hn ho
  rcases Nat.lt_or_ge 8468 n with h | h
  · exact h2 n h ho
  · exact h1 n hn h ho

end OMA.R_OeisA255916_conjecture_1_R1_H1_R1_H2_R1_H2_R1
