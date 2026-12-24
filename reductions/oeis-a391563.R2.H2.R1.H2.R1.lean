import OMAReductions.R_oeis_a391563_R2_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a391563.R2.H2.R1 at n = 320 (cases in [171, 320]). -/

namespace OMA.R_oeis_a391563_R2_H2_R1_H2_R1

private theorem exists_171 (hc1 : Odd 171) (hc2 : ¬ (171 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 171 :=
  by exact ⟨139, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_172 (hc1 : Odd 172) (hc2 : ¬ (172 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 172 :=
  by exact absurd hc1 (by decide)
private theorem exists_173 (hc1 : Odd 173) (hc2 : ¬ (173 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 173 :=
  by exact ⟨139, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_174 (hc1 : Odd 174) (hc2 : ¬ (174 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 174 :=
  by exact absurd hc1 (by decide)
private theorem exists_175 (hc1 : Odd 175) (hc2 : ¬ (175 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 175 :=
  by exact absurd (by norm_num) hc2
private theorem exists_176 (hc1 : Odd 176) (hc2 : ¬ (176 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 176 :=
  by exact absurd hc1 (by decide)
private theorem exists_177 (hc1 : Odd 177) (hc2 : ¬ (177 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 177 :=
  by exact ⟨163, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_178 (hc1 : Odd 178) (hc2 : ¬ (178 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 178 :=
  by exact absurd hc1 (by decide)
private theorem exists_179 (hc1 : Odd 179) (hc2 : ¬ (179 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 179 :=
  by exact ⟨163, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_180 (hc1 : Odd 180) (hc2 : ¬ (180 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 180 :=
  by exact absurd hc1 (by decide)
private theorem exists_181 (hc1 : Odd 181) (hc2 : ¬ (181 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 181 :=
  by exact absurd (by norm_num) hc2
private theorem exists_182 (hc1 : Odd 182) (hc2 : ¬ (182 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 182 :=
  by exact absurd hc1 (by decide)
private theorem exists_183 (hc1 : Odd 183) (hc2 : ¬ (183 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 183 :=
  by exact absurd (by norm_num) hc2
private theorem exists_184 (hc1 : Odd 184) (hc2 : ¬ (184 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 184 :=
  by exact absurd hc1 (by decide)
private theorem exists_185 (hc1 : Odd 185) (hc2 : ¬ (185 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 185 :=
  by exact ⟨151, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_186 (hc1 : Odd 186) (hc2 : ¬ (186 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 186 :=
  by exact absurd hc1 (by decide)
private theorem exists_187 (hc1 : Odd 187) (hc2 : ¬ (187 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 187 :=
  by exact ⟨173, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_188 (hc1 : Odd 188) (hc2 : ¬ (188 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 188 :=
  by exact absurd hc1 (by decide)
private theorem exists_189 (hc1 : Odd 189) (hc2 : ¬ (189 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 189 :=
  by exact ⟨157, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_190 (hc1 : Odd 190) (hc2 : ¬ (190 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 190 :=
  by exact absurd hc1 (by decide)
private theorem exists_191 (hc1 : Odd 191) (hc2 : ¬ (191 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 191 :=
  by exact ⟨157, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_192 (hc1 : Odd 192) (hc2 : ¬ (192 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 192 :=
  by exact absurd hc1 (by decide)
private theorem exists_193 (hc1 : Odd 193) (hc2 : ¬ (193 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 193 :=
  by exact absurd (by norm_num) hc2
private theorem exists_194 (hc1 : Odd 194) (hc2 : ¬ (194 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 194 :=
  by exact absurd hc1 (by decide)
private theorem exists_195 (hc1 : Odd 195) (hc2 : ¬ (195 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 195 :=
  by exact absurd (by norm_num) hc2
private theorem exists_196 (hc1 : Odd 196) (hc2 : ¬ (196 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 196 :=
  by exact absurd hc1 (by decide)
private theorem exists_197 (hc1 : Odd 197) (hc2 : ¬ (197 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 197 :=
  by exact ⟨163, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_198 (hc1 : Odd 198) (hc2 : ¬ (198 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 198 :=
  by exact absurd hc1 (by decide)
private theorem exists_199 (hc1 : Odd 199) (hc2 : ¬ (199 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 199 :=
  by exact absurd (by norm_num) hc2
private theorem exists_200 (hc1 : Odd 200) (hc2 : ¬ (200 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 200 :=
  by exact absurd hc1 (by decide)
private theorem exists_201 (hc1 : Odd 201) (hc2 : ¬ (201 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 201 :=
  by exact absurd (by norm_num) hc2
private theorem exists_202 (hc1 : Odd 202) (hc2 : ¬ (202 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 202 :=
  by exact absurd hc1 (by decide)
private theorem exists_203 (hc1 : Odd 203) (hc2 : ¬ (203 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 203 :=
  by exact ⟨127, 67, by norm_num, by norm_num, by decide⟩
private theorem exists_204 (hc1 : Odd 204) (hc2 : ¬ (204 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 204 :=
  by exact absurd hc1 (by decide)
private theorem exists_205 (hc1 : Odd 205) (hc2 : ¬ (205 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 205 :=
  by exact ⟨173, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_206 (hc1 : Odd 206) (hc2 : ¬ (206 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 206 :=
  by exact absurd hc1 (by decide)
private theorem exists_207 (hc1 : Odd 207) (hc2 : ¬ (207 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 207 :=
  by exact ⟨193, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_208 (hc1 : Odd 208) (hc2 : ¬ (208 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 208 :=
  by exact absurd hc1 (by decide)
private theorem exists_209 (hc1 : Odd 209) (hc2 : ¬ (209 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 209 :=
  by exact ⟨193, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_210 (hc1 : Odd 210) (hc2 : ¬ (210 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 210 :=
  by exact absurd hc1 (by decide)
private theorem exists_211 (hc1 : Odd 211) (hc2 : ¬ (211 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 211 :=
  by exact ⟨179, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_212 (hc1 : Odd 212) (hc2 : ¬ (212 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 212 :=
  by exact absurd hc1 (by decide)
private theorem exists_213 (hc1 : Odd 213) (hc2 : ¬ (213 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 213 :=
  by exact absurd (by norm_num) hc2
private theorem exists_214 (hc1 : Odd 214) (hc2 : ¬ (214 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 214 :=
  by exact absurd hc1 (by decide)
private theorem exists_215 (hc1 : Odd 215) (hc2 : ¬ (215 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 215 :=
  by exact ⟨181, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_216 (hc1 : Odd 216) (hc2 : ¬ (216 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 216 :=
  by exact absurd hc1 (by decide)
private theorem exists_217 (hc1 : Odd 217) (hc2 : ¬ (217 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 217 :=
  by exact ⟨179, 83, by norm_num, by norm_num, by decide⟩
private theorem exists_218 (hc1 : Odd 218) (hc2 : ¬ (218 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 218 :=
  by exact absurd hc1 (by decide)
private theorem exists_219 (hc1 : Odd 219) (hc2 : ¬ (219 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 219 :=
  by exact ⟨127, 29, by norm_num, by norm_num, by decide⟩
private theorem exists_220 (hc1 : Odd 220) (hc2 : ¬ (220 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 220 :=
  by exact absurd hc1 (by decide)
private theorem exists_221 (hc1 : Odd 221) (hc2 : ¬ (221 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 221 :=
  by exact ⟨109, 211, by norm_num, by norm_num, by decide⟩
private theorem exists_222 (hc1 : Odd 222) (hc2 : ¬ (222 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 222 :=
  by exact absurd hc1 (by decide)
private theorem exists_223 (hc1 : Odd 223) (hc2 : ¬ (223 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 223 :=
  by exact ⟨191, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_224 (hc1 : Odd 224) (hc2 : ¬ (224 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 224 :=
  by exact absurd hc1 (by decide)
private theorem exists_225 (hc1 : Odd 225) (hc2 : ¬ (225 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 225 :=
  by exact absurd (by norm_num) hc2
private theorem exists_226 (hc1 : Odd 226) (hc2 : ¬ (226 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 226 :=
  by exact absurd hc1 (by decide)
private theorem exists_227 (hc1 : Odd 227) (hc2 : ¬ (227 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 227 :=
  by exact ⟨193, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_228 (hc1 : Odd 228) (hc2 : ¬ (228 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 228 :=
  by exact absurd hc1 (by decide)
private theorem exists_229 (hc1 : Odd 229) (hc2 : ¬ (229 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 229 :=
  by exact absurd (by norm_num) hc2
private theorem exists_230 (hc1 : Odd 230) (hc2 : ¬ (230 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 230 :=
  by exact absurd hc1 (by decide)
private theorem exists_231 (hc1 : Odd 231) (hc2 : ¬ (231 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 231 :=
  by exact absurd (by norm_num) hc2
private theorem exists_232 (hc1 : Odd 232) (hc2 : ¬ (232 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 232 :=
  by exact absurd hc1 (by decide)
private theorem exists_233 (hc1 : Odd 233) (hc2 : ¬ (233 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 233 :=
  by exact ⟨199, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_234 (hc1 : Odd 234) (hc2 : ¬ (234 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 234 :=
  by exact absurd hc1 (by decide)
private theorem exists_235 (hc1 : Odd 235) (hc2 : ¬ (235 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 235 :=
  by exact absurd (by norm_num) hc2
private theorem exists_236 (hc1 : Odd 236) (hc2 : ¬ (236 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 236 :=
  by exact absurd hc1 (by decide)
private theorem exists_237 (hc1 : Odd 237) (hc2 : ¬ (237 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 237 :=
  by exact ⟨223, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_238 (hc1 : Odd 238) (hc2 : ¬ (238 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 238 :=
  by exact absurd hc1 (by decide)
private theorem exists_239 (hc1 : Odd 239) (hc2 : ¬ (239 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 239 :=
  by exact ⟨223, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_240 (hc1 : Odd 240) (hc2 : ¬ (240 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 240 :=
  by exact absurd hc1 (by decide)
private theorem exists_241 (hc1 : Odd 241) (hc2 : ¬ (241 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 241 :=
  by exact absurd (by norm_num) hc2
private theorem exists_242 (hc1 : Odd 242) (hc2 : ¬ (242 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 242 :=
  by exact absurd hc1 (by decide)
private theorem exists_243 (hc1 : Odd 243) (hc2 : ¬ (243 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 243 :=
  by exact absurd (by norm_num) hc2
private theorem exists_244 (hc1 : Odd 244) (hc2 : ¬ (244 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 244 :=
  by exact absurd hc1 (by decide)
private theorem exists_245 (hc1 : Odd 245) (hc2 : ¬ (245 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 245 :=
  by exact ⟨211, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_246 (hc1 : Odd 246) (hc2 : ¬ (246 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 246 :=
  by exact absurd hc1 (by decide)
private theorem exists_247 (hc1 : Odd 247) (hc2 : ¬ (247 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 247 :=
  by exact ⟨233, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_248 (hc1 : Odd 248) (hc2 : ¬ (248 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 248 :=
  by exact absurd hc1 (by decide)
private theorem exists_249 (hc1 : Odd 249) (hc2 : ¬ (249 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 249 :=
  by exact ⟨157, 29, by norm_num, by norm_num, by decide⟩
private theorem exists_250 (hc1 : Odd 250) (hc2 : ¬ (250 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 250 :=
  by exact absurd hc1 (by decide)
private theorem exists_251 (hc1 : Odd 251) (hc2 : ¬ (251 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 251 :=
  by exact ⟨139, 211, by norm_num, by norm_num, by decide⟩
private theorem exists_252 (hc1 : Odd 252) (hc2 : ¬ (252 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 252 :=
  by exact absurd hc1 (by decide)
private theorem exists_253 (hc1 : Odd 253) (hc2 : ¬ (253 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 253 :=
  by exact absurd (by norm_num) hc2
private theorem exists_254 (hc1 : Odd 254) (hc2 : ¬ (254 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 254 :=
  by exact absurd hc1 (by decide)
private theorem exists_255 (hc1 : Odd 255) (hc2 : ¬ (255 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 255 :=
  by exact ⟨223, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_256 (hc1 : Odd 256) (hc2 : ¬ (256 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 256 :=
  by exact absurd hc1 (by decide)
private theorem exists_257 (hc1 : Odd 257) (hc2 : ¬ (257 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 257 :=
  by exact ⟨223, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_258 (hc1 : Odd 258) (hc2 : ¬ (258 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 258 :=
  by exact absurd hc1 (by decide)
private theorem exists_259 (hc1 : Odd 259) (hc2 : ¬ (259 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 259 :=
  by exact absurd (by norm_num) hc2
private theorem exists_260 (hc1 : Odd 260) (hc2 : ¬ (260 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 260 :=
  by exact absurd hc1 (by decide)
private theorem exists_261 (hc1 : Odd 261) (hc2 : ¬ (261 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 261 :=
  by exact ⟨229, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_262 (hc1 : Odd 262) (hc2 : ¬ (262 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 262 :=
  by exact absurd hc1 (by decide)
private theorem exists_263 (hc1 : Odd 263) (hc2 : ¬ (263 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 263 :=
  by exact ⟨229, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_264 (hc1 : Odd 264) (hc2 : ¬ (264 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 264 :=
  by exact absurd hc1 (by decide)
private theorem exists_265 (hc1 : Odd 265) (hc2 : ¬ (265 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 265 :=
  by exact absurd (by norm_num) hc2
private theorem exists_266 (hc1 : Odd 266) (hc2 : ¬ (266 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 266 :=
  by exact absurd hc1 (by decide)
private theorem exists_267 (hc1 : Odd 267) (hc2 : ¬ (267 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 267 :=
  by exact ⟨233, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_268 (hc1 : Odd 268) (hc2 : ¬ (268 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 268 :=
  by exact absurd hc1 (by decide)
private theorem exists_269 (hc1 : Odd 269) (hc2 : ¬ (269 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 269 :=
  by exact ⟨193, 67, by norm_num, by norm_num, by decide⟩
private theorem exists_270 (hc1 : Odd 270) (hc2 : ¬ (270 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 270 :=
  by exact absurd hc1 (by decide)
private theorem exists_271 (hc1 : Odd 271) (hc2 : ¬ (271 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 271 :=
  by exact absurd (by norm_num) hc2
private theorem exists_272 (hc1 : Odd 272) (hc2 : ¬ (272 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 272 :=
  by exact absurd hc1 (by decide)
private theorem exists_273 (hc1 : Odd 273) (hc2 : ¬ (273 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 273 :=
  by exact absurd (by norm_num) hc2
private theorem exists_274 (hc1 : Odd 274) (hc2 : ¬ (274 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 274 :=
  by exact absurd hc1 (by decide)
private theorem exists_275 (hc1 : Odd 275) (hc2 : ¬ (275 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 275 :=
  by exact ⟨241, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_276 (hc1 : Odd 276) (hc2 : ¬ (276 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 276 :=
  by exact absurd hc1 (by decide)
private theorem exists_277 (hc1 : Odd 277) (hc2 : ¬ (277 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 277 :=
  by exact ⟨263, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_278 (hc1 : Odd 278) (hc2 : ¬ (278 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 278 :=
  by exact absurd hc1 (by decide)
private theorem exists_279 (hc1 : Odd 279) (hc2 : ¬ (279 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 279 :=
  by exact absurd (by norm_num) hc2
private theorem exists_280 (hc1 : Odd 280) (hc2 : ¬ (280 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 280 :=
  by exact absurd hc1 (by decide)
private theorem exists_281 (hc1 : Odd 281) (hc2 : ¬ (281 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 281 :=
  by exact ⟨139, 241, by norm_num, by norm_num, by decide⟩
private theorem exists_282 (hc1 : Odd 282) (hc2 : ¬ (282 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 282 :=
  by exact absurd hc1 (by decide)
private theorem exists_283 (hc1 : Odd 283) (hc2 : ¬ (283 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 283 :=
  by exact absurd (by norm_num) hc2
private theorem exists_284 (hc1 : Odd 284) (hc2 : ¬ (284 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 284 :=
  by exact absurd hc1 (by decide)
private theorem exists_285 (hc1 : Odd 285) (hc2 : ¬ (285 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 285 :=
  by exact absurd (by norm_num) hc2
private theorem exists_286 (hc1 : Odd 286) (hc2 : ¬ (286 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 286 :=
  by exact absurd hc1 (by decide)
private theorem exists_287 (hc1 : Odd 287) (hc2 : ¬ (287 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 287 :=
  by exact ⟨271, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_288 (hc1 : Odd 288) (hc2 : ¬ (288 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 288 :=
  by exact absurd hc1 (by decide)
private theorem exists_289 (hc1 : Odd 289) (hc2 : ¬ (289 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 289 :=
  by exact ⟨257, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_290 (hc1 : Odd 290) (hc2 : ¬ (290 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 290 :=
  by exact absurd hc1 (by decide)
private theorem exists_291 (hc1 : Odd 291) (hc2 : ¬ (291 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 291 :=
  by exact ⟨199, 29, by norm_num, by norm_num, by decide⟩
private theorem exists_292 (hc1 : Odd 292) (hc2 : ¬ (292 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 292 :=
  by exact absurd hc1 (by decide)
private theorem exists_293 (hc1 : Odd 293) (hc2 : ¬ (293 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 293 :=
  by exact ⟨277, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_294 (hc1 : Odd 294) (hc2 : ¬ (294 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 294 :=
  by exact absurd hc1 (by decide)
private theorem exists_295 (hc1 : Odd 295) (hc2 : ¬ (295 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 295 :=
  by exact absurd (by norm_num) hc2
private theorem exists_296 (hc1 : Odd 296) (hc2 : ¬ (296 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 296 :=
  by exact absurd hc1 (by decide)
private theorem exists_297 (hc1 : Odd 297) (hc2 : ¬ (297 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 297 :=
  by exact ⟨283, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_298 (hc1 : Odd 298) (hc2 : ¬ (298 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 298 :=
  by exact absurd hc1 (by decide)
private theorem exists_299 (hc1 : Odd 299) (hc2 : ¬ (299 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 299 :=
  by exact ⟨283, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_300 (hc1 : Odd 300) (hc2 : ¬ (300 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 300 :=
  by exact absurd hc1 (by decide)
private theorem exists_301 (hc1 : Odd 301) (hc2 : ¬ (301 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 301 :=
  by exact ⟨269, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_302 (hc1 : Odd 302) (hc2 : ¬ (302 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 302 :=
  by exact absurd hc1 (by decide)
private theorem exists_303 (hc1 : Odd 303) (hc2 : ¬ (303 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 303 :=
  by exact ⟨271, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_304 (hc1 : Odd 304) (hc2 : ¬ (304 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 304 :=
  by exact absurd hc1 (by decide)
private theorem exists_305 (hc1 : Odd 305) (hc2 : ¬ (305 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 305 :=
  by exact ⟨271, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_306 (hc1 : Odd 306) (hc2 : ¬ (306 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 306 :=
  by exact absurd hc1 (by decide)
private theorem exists_307 (hc1 : Odd 307) (hc2 : ¬ (307 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 307 :=
  by exact ⟨293, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_308 (hc1 : Odd 308) (hc2 : ¬ (308 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 308 :=
  by exact absurd hc1 (by decide)
private theorem exists_309 (hc1 : Odd 309) (hc2 : ¬ (309 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 309 :=
  by exact absurd (by norm_num) hc2
private theorem exists_310 (hc1 : Odd 310) (hc2 : ¬ (310 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 310 :=
  by exact absurd hc1 (by decide)
private theorem exists_311 (hc1 : Odd 311) (hc2 : ¬ (311 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 311 :=
  by exact ⟨277, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_312 (hc1 : Odd 312) (hc2 : ¬ (312 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 312 :=
  by exact absurd hc1 (by decide)
private theorem exists_313 (hc1 : Odd 313) (hc2 : ¬ (313 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 313 :=
  by exact absurd (by norm_num) hc2
private theorem exists_314 (hc1 : Odd 314) (hc2 : ¬ (314 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 314 :=
  by exact absurd hc1 (by decide)
private theorem exists_315 (hc1 : Odd 315) (hc2 : ¬ (315 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 315 :=
  by exact absurd (by norm_num) hc2
private theorem exists_316 (hc1 : Odd 316) (hc2 : ¬ (316 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 316 :=
  by exact absurd hc1 (by decide)
private theorem exists_317 (hc1 : Odd 317) (hc2 : ¬ (317 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 317 :=
  by exact ⟨283, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_318 (hc1 : Odd 318) (hc2 : ¬ (318 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 318 :=
  by exact absurd hc1 (by decide)
private theorem exists_319 (hc1 : Odd 319) (hc2 : ¬ (319 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 319 :=
  by exact absurd (by norm_num) hc2
private theorem exists_320 (hc1 : Odd 320) (hc2 : ¬ (320 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 320 :=
  by exact absurd hc1 (by decide)

private theorem block_171_195 (n : ℕ) (hlo : 171 ≤ n) (hhi : n ≤ 195) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_171 h0 h1
  · exact exists_172 h0 h1
  · exact exists_173 h0 h1
  · exact exists_174 h0 h1
  · exact exists_175 h0 h1
  · exact exists_176 h0 h1
  · exact exists_177 h0 h1
  · exact exists_178 h0 h1
  · exact exists_179 h0 h1
  · exact exists_180 h0 h1
  · exact exists_181 h0 h1
  · exact exists_182 h0 h1
  · exact exists_183 h0 h1
  · exact exists_184 h0 h1
  · exact exists_185 h0 h1
  · exact exists_186 h0 h1
  · exact exists_187 h0 h1
  · exact exists_188 h0 h1
  · exact exists_189 h0 h1
  · exact exists_190 h0 h1
  · exact exists_191 h0 h1
  · exact exists_192 h0 h1
  · exact exists_193 h0 h1
  · exact exists_194 h0 h1
  · exact exists_195 h0 h1
private theorem block_196_220 (n : ℕ) (hlo : 196 ≤ n) (hhi : n ≤ 220) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_196 h0 h1
  · exact exists_197 h0 h1
  · exact exists_198 h0 h1
  · exact exists_199 h0 h1
  · exact exists_200 h0 h1
  · exact exists_201 h0 h1
  · exact exists_202 h0 h1
  · exact exists_203 h0 h1
  · exact exists_204 h0 h1
  · exact exists_205 h0 h1
  · exact exists_206 h0 h1
  · exact exists_207 h0 h1
  · exact exists_208 h0 h1
  · exact exists_209 h0 h1
  · exact exists_210 h0 h1
  · exact exists_211 h0 h1
  · exact exists_212 h0 h1
  · exact exists_213 h0 h1
  · exact exists_214 h0 h1
  · exact exists_215 h0 h1
  · exact exists_216 h0 h1
  · exact exists_217 h0 h1
  · exact exists_218 h0 h1
  · exact exists_219 h0 h1
  · exact exists_220 h0 h1
private theorem block_221_245 (n : ℕ) (hlo : 221 ≤ n) (hhi : n ≤ 245) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_221 h0 h1
  · exact exists_222 h0 h1
  · exact exists_223 h0 h1
  · exact exists_224 h0 h1
  · exact exists_225 h0 h1
  · exact exists_226 h0 h1
  · exact exists_227 h0 h1
  · exact exists_228 h0 h1
  · exact exists_229 h0 h1
  · exact exists_230 h0 h1
  · exact exists_231 h0 h1
  · exact exists_232 h0 h1
  · exact exists_233 h0 h1
  · exact exists_234 h0 h1
  · exact exists_235 h0 h1
  · exact exists_236 h0 h1
  · exact exists_237 h0 h1
  · exact exists_238 h0 h1
  · exact exists_239 h0 h1
  · exact exists_240 h0 h1
  · exact exists_241 h0 h1
  · exact exists_242 h0 h1
  · exact exists_243 h0 h1
  · exact exists_244 h0 h1
  · exact exists_245 h0 h1
private theorem block_246_270 (n : ℕ) (hlo : 246 ≤ n) (hhi : n ≤ 270) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_246 h0 h1
  · exact exists_247 h0 h1
  · exact exists_248 h0 h1
  · exact exists_249 h0 h1
  · exact exists_250 h0 h1
  · exact exists_251 h0 h1
  · exact exists_252 h0 h1
  · exact exists_253 h0 h1
  · exact exists_254 h0 h1
  · exact exists_255 h0 h1
  · exact exists_256 h0 h1
  · exact exists_257 h0 h1
  · exact exists_258 h0 h1
  · exact exists_259 h0 h1
  · exact exists_260 h0 h1
  · exact exists_261 h0 h1
  · exact exists_262 h0 h1
  · exact exists_263 h0 h1
  · exact exists_264 h0 h1
  · exact exists_265 h0 h1
  · exact exists_266 h0 h1
  · exact exists_267 h0 h1
  · exact exists_268 h0 h1
  · exact exists_269 h0 h1
  · exact exists_270 h0 h1
private theorem block_271_295 (n : ℕ) (hlo : 271 ≤ n) (hhi : n ≤ 295) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_271 h0 h1
  · exact exists_272 h0 h1
  · exact exists_273 h0 h1
  · exact exists_274 h0 h1
  · exact exists_275 h0 h1
  · exact exists_276 h0 h1
  · exact exists_277 h0 h1
  · exact exists_278 h0 h1
  · exact exists_279 h0 h1
  · exact exists_280 h0 h1
  · exact exists_281 h0 h1
  · exact exists_282 h0 h1
  · exact exists_283 h0 h1
  · exact exists_284 h0 h1
  · exact exists_285 h0 h1
  · exact exists_286 h0 h1
  · exact exists_287 h0 h1
  · exact exists_288 h0 h1
  · exact exists_289 h0 h1
  · exact exists_290 h0 h1
  · exact exists_291 h0 h1
  · exact exists_292 h0 h1
  · exact exists_293 h0 h1
  · exact exists_294 h0 h1
  · exact exists_295 h0 h1
private theorem block_296_320 (n : ℕ) (hlo : 296 ≤ n) (hhi : n ≤ 320) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_296 h0 h1
  · exact exists_297 h0 h1
  · exact exists_298 h0 h1
  · exact exists_299 h0 h1
  · exact exists_300 h0 h1
  · exact exists_301 h0 h1
  · exact exists_302 h0 h1
  · exact exists_303 h0 h1
  · exact exists_304 h0 h1
  · exact exists_305 h0 h1
  · exact exists_306 h0 h1
  · exact exists_307 h0 h1
  · exact exists_308 h0 h1
  · exact exists_309 h0 h1
  · exact exists_310 h0 h1
  · exact exists_311 h0 h1
  · exact exists_312 h0 h1
  · exact exists_313 h0 h1
  · exact exists_314 h0 h1
  · exact exists_315 h0 h1
  · exact exists_316 h0 h1
  · exact exists_317 h0 h1
  · exact exists_318 h0 h1
  · exact exists_319 h0 h1
  · exact exists_320 h0 h1

private theorem of_range (n : ℕ) (hlo : 171 ≤ n) (hN : n ≤ 320) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  rcases Nat.lt_or_ge n 196 with h196 | h196
  · exact block_171_195 n hlo (Nat.lt_succ_iff.mp h196) h0 h1
  rcases Nat.lt_or_ge n 221 with h221 | h221
  · exact block_196_220 n h196 (Nat.lt_succ_iff.mp h221) h0 h1
  rcases Nat.lt_or_ge n 246 with h246 | h246
  · exact block_221_245 n h221 (Nat.lt_succ_iff.mp h246) h0 h1
  rcases Nat.lt_or_ge n 271 with h271 | h271
  · exact block_246_270 n h246 (Nat.lt_succ_iff.mp h271) h0 h1
  rcases Nat.lt_or_ge n 296 with h296 | h296
  · exact block_271_295 n h271 (Nat.lt_succ_iff.mp h296) h0 h1
  exact block_296_320 n h296 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 170 < n → n ≤ 320 → Odd n → ¬ (n - 2).Prime → ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n

def H2 : Prop := ∀ n : ℕ, 320 < n → Odd n → ¬ (n - 2).Prime → ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 171 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a391563_R2_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 320
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a391563_R2_H2_R1_H2_R1
