import OMAReductions.R_oeis_a391563_R2_H1_R1
import Mathlib

/-! Threshold split for H2 of oeis-a391563.R2.H1.R1 at n = 320 (cases in [171, 320]). -/

namespace OMA.R_oeis_a391563_R2_H1_R1_H2_R1

private theorem exists_171 (hc1 : Even 171) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 171 :=
  by exact absurd hc1 (by decide)
private theorem exists_172 (hc1 : Even 172) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 172 :=
  by exact ⟨167, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_173 (hc1 : Even 173) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 173 :=
  by exact absurd hc1 (by decide)
private theorem exists_174 (hc1 : Even 174) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 174 :=
  by exact ⟨167, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_175 (hc1 : Even 175) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 175 :=
  by exact absurd hc1 (by decide)
private theorem exists_176 (hc1 : Even 176) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 176 :=
  by exact ⟨173, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_177 (hc1 : Even 177) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 177 :=
  by exact absurd hc1 (by decide)
private theorem exists_178 (hc1 : Even 178) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 178 :=
  by exact ⟨173, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_179 (hc1 : Even 179) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 179 :=
  by exact absurd hc1 (by decide)
private theorem exists_180 (hc1 : Even 180) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 180 :=
  by exact ⟨173, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_181 (hc1 : Even 181) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 181 :=
  by exact absurd hc1 (by decide)
private theorem exists_182 (hc1 : Even 182) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 182 :=
  by exact ⟨179, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_183 (hc1 : Even 183) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 183 :=
  by exact absurd hc1 (by decide)
private theorem exists_184 (hc1 : Even 184) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 184 :=
  by exact ⟨181, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_185 (hc1 : Even 185) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 185 :=
  by exact absurd hc1 (by decide)
private theorem exists_186 (hc1 : Even 186) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 186 :=
  by exact ⟨181, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_187 (hc1 : Even 187) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 187 :=
  by exact absurd hc1 (by decide)
private theorem exists_188 (hc1 : Even 188) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 188 :=
  by exact ⟨181, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_189 (hc1 : Even 189) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 189 :=
  by exact absurd hc1 (by decide)
private theorem exists_190 (hc1 : Even 190) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 190 :=
  by exact ⟨179, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_191 (hc1 : Even 191) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 191 :=
  by exact absurd hc1 (by decide)
private theorem exists_192 (hc1 : Even 192) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 192 :=
  by exact ⟨181, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_193 (hc1 : Even 193) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 193 :=
  by exact absurd hc1 (by decide)
private theorem exists_194 (hc1 : Even 194) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 194 :=
  by exact ⟨191, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_195 (hc1 : Even 195) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 195 :=
  by exact absurd hc1 (by decide)
private theorem exists_196 (hc1 : Even 196) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 196 :=
  by exact ⟨193, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_197 (hc1 : Even 197) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 197 :=
  by exact absurd hc1 (by decide)
private theorem exists_198 (hc1 : Even 198) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 198 :=
  by exact ⟨193, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_199 (hc1 : Even 199) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 199 :=
  by exact absurd hc1 (by decide)
private theorem exists_200 (hc1 : Even 200) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 200 :=
  by exact ⟨197, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_201 (hc1 : Even 201) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 201 :=
  by exact absurd hc1 (by decide)
private theorem exists_202 (hc1 : Even 202) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 202 :=
  by exact ⟨199, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_203 (hc1 : Even 203) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 203 :=
  by exact absurd hc1 (by decide)
private theorem exists_204 (hc1 : Even 204) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 204 :=
  by exact ⟨199, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_205 (hc1 : Even 205) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 205 :=
  by exact absurd hc1 (by decide)
private theorem exists_206 (hc1 : Even 206) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 206 :=
  by exact ⟨199, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_207 (hc1 : Even 207) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 207 :=
  by exact absurd hc1 (by decide)
private theorem exists_208 (hc1 : Even 208) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 208 :=
  by exact ⟨197, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_209 (hc1 : Even 209) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 209 :=
  by exact absurd hc1 (by decide)
private theorem exists_210 (hc1 : Even 210) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 210 :=
  by exact ⟨199, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_211 (hc1 : Even 211) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 211 :=
  by exact absurd hc1 (by decide)
private theorem exists_212 (hc1 : Even 212) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 212 :=
  by exact ⟨181, 13, by norm_num, by norm_num, by decide⟩
private theorem exists_213 (hc1 : Even 213) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 213 :=
  by exact absurd hc1 (by decide)
private theorem exists_214 (hc1 : Even 214) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 214 :=
  by exact ⟨211, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_215 (hc1 : Even 215) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 215 :=
  by exact absurd hc1 (by decide)
private theorem exists_216 (hc1 : Even 216) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 216 :=
  by exact ⟨211, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_217 (hc1 : Even 217) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 217 :=
  by exact absurd hc1 (by decide)
private theorem exists_218 (hc1 : Even 218) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 218 :=
  by exact ⟨211, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_219 (hc1 : Even 219) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 219 :=
  by exact absurd hc1 (by decide)
private theorem exists_220 (hc1 : Even 220) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 220 :=
  by exact ⟨149, 17, by norm_num, by norm_num, by decide⟩
private theorem exists_221 (hc1 : Even 221) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 221 :=
  by exact absurd hc1 (by decide)
private theorem exists_222 (hc1 : Even 222) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 222 :=
  by exact ⟨211, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_223 (hc1 : Even 223) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 223 :=
  by exact absurd hc1 (by decide)
private theorem exists_224 (hc1 : Even 224) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 224 :=
  by exact ⟨193, 13, by norm_num, by norm_num, by decide⟩
private theorem exists_225 (hc1 : Even 225) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 225 :=
  by exact absurd hc1 (by decide)
private theorem exists_226 (hc1 : Even 226) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 226 :=
  by exact ⟨223, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_227 (hc1 : Even 227) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 227 :=
  by exact absurd hc1 (by decide)
private theorem exists_228 (hc1 : Even 228) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 228 :=
  by exact ⟨223, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_229 (hc1 : Even 229) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 229 :=
  by exact absurd hc1 (by decide)
private theorem exists_230 (hc1 : Even 230) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 230 :=
  by exact ⟨227, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_231 (hc1 : Even 231) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 231 :=
  by exact absurd hc1 (by decide)
private theorem exists_232 (hc1 : Even 232) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 232 :=
  by exact ⟨229, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_233 (hc1 : Even 233) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 233 :=
  by exact absurd hc1 (by decide)
private theorem exists_234 (hc1 : Even 234) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 234 :=
  by exact ⟨229, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_235 (hc1 : Even 235) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 235 :=
  by exact absurd hc1 (by decide)
private theorem exists_236 (hc1 : Even 236) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 236 :=
  by exact ⟨233, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_237 (hc1 : Even 237) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 237 :=
  by exact absurd hc1 (by decide)
private theorem exists_238 (hc1 : Even 238) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 238 :=
  by exact ⟨233, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_239 (hc1 : Even 239) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 239 :=
  by exact absurd hc1 (by decide)
private theorem exists_240 (hc1 : Even 240) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 240 :=
  by exact ⟨233, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_241 (hc1 : Even 241) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 241 :=
  by exact absurd hc1 (by decide)
private theorem exists_242 (hc1 : Even 242) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 242 :=
  by exact ⟨239, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_243 (hc1 : Even 243) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 243 :=
  by exact absurd hc1 (by decide)
private theorem exists_244 (hc1 : Even 244) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 244 :=
  by exact ⟨241, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_245 (hc1 : Even 245) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 245 :=
  by exact absurd hc1 (by decide)
private theorem exists_246 (hc1 : Even 246) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 246 :=
  by exact ⟨241, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_247 (hc1 : Even 247) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 247 :=
  by exact absurd hc1 (by decide)
private theorem exists_248 (hc1 : Even 248) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 248 :=
  by exact ⟨241, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_249 (hc1 : Even 249) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 249 :=
  by exact absurd hc1 (by decide)
private theorem exists_250 (hc1 : Even 250) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 250 :=
  by exact ⟨239, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_251 (hc1 : Even 251) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 251 :=
  by exact absurd hc1 (by decide)
private theorem exists_252 (hc1 : Even 252) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 252 :=
  by exact ⟨241, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_253 (hc1 : Even 253) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 253 :=
  by exact absurd hc1 (by decide)
private theorem exists_254 (hc1 : Even 254) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 254 :=
  by exact ⟨251, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_255 (hc1 : Even 255) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 255 :=
  by exact absurd hc1 (by decide)
private theorem exists_256 (hc1 : Even 256) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 256 :=
  by exact ⟨251, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_257 (hc1 : Even 257) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 257 :=
  by exact absurd hc1 (by decide)
private theorem exists_258 (hc1 : Even 258) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 258 :=
  by exact ⟨251, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_259 (hc1 : Even 259) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 259 :=
  by exact absurd hc1 (by decide)
private theorem exists_260 (hc1 : Even 260) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 260 :=
  by exact ⟨257, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_261 (hc1 : Even 261) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 261 :=
  by exact absurd hc1 (by decide)
private theorem exists_262 (hc1 : Even 262) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 262 :=
  by exact ⟨257, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_263 (hc1 : Even 263) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 263 :=
  by exact absurd hc1 (by decide)
private theorem exists_264 (hc1 : Even 264) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 264 :=
  by exact ⟨257, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_265 (hc1 : Even 265) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 265 :=
  by exact absurd hc1 (by decide)
private theorem exists_266 (hc1 : Even 266) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 266 :=
  by exact ⟨263, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_267 (hc1 : Even 267) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 267 :=
  by exact absurd hc1 (by decide)
private theorem exists_268 (hc1 : Even 268) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 268 :=
  by exact ⟨263, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_269 (hc1 : Even 269) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 269 :=
  by exact absurd hc1 (by decide)
private theorem exists_270 (hc1 : Even 270) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 270 :=
  by exact ⟨263, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_271 (hc1 : Even 271) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 271 :=
  by exact absurd hc1 (by decide)
private theorem exists_272 (hc1 : Even 272) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 272 :=
  by exact ⟨269, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_273 (hc1 : Even 273) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 273 :=
  by exact absurd hc1 (by decide)
private theorem exists_274 (hc1 : Even 274) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 274 :=
  by exact ⟨271, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_275 (hc1 : Even 275) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 275 :=
  by exact absurd hc1 (by decide)
private theorem exists_276 (hc1 : Even 276) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 276 :=
  by exact ⟨271, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_277 (hc1 : Even 277) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 277 :=
  by exact absurd hc1 (by decide)
private theorem exists_278 (hc1 : Even 278) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 278 :=
  by exact ⟨271, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_279 (hc1 : Even 279) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 279 :=
  by exact absurd hc1 (by decide)
private theorem exists_280 (hc1 : Even 280) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 280 :=
  by exact ⟨277, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_281 (hc1 : Even 281) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 281 :=
  by exact absurd hc1 (by decide)
private theorem exists_282 (hc1 : Even 282) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 282 :=
  by exact ⟨277, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_283 (hc1 : Even 283) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 283 :=
  by exact absurd hc1 (by decide)
private theorem exists_284 (hc1 : Even 284) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 284 :=
  by exact ⟨281, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_285 (hc1 : Even 285) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 285 :=
  by exact absurd hc1 (by decide)
private theorem exists_286 (hc1 : Even 286) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 286 :=
  by exact ⟨283, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_287 (hc1 : Even 287) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 287 :=
  by exact absurd hc1 (by decide)
private theorem exists_288 (hc1 : Even 288) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 288 :=
  by exact ⟨283, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_289 (hc1 : Even 289) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 289 :=
  by exact absurd hc1 (by decide)
private theorem exists_290 (hc1 : Even 290) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 290 :=
  by exact ⟨283, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_291 (hc1 : Even 291) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 291 :=
  by exact absurd hc1 (by decide)
private theorem exists_292 (hc1 : Even 292) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 292 :=
  by exact ⟨281, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_293 (hc1 : Even 293) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 293 :=
  by exact absurd hc1 (by decide)
private theorem exists_294 (hc1 : Even 294) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 294 :=
  by exact ⟨283, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_295 (hc1 : Even 295) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 295 :=
  by exact absurd hc1 (by decide)
private theorem exists_296 (hc1 : Even 296) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 296 :=
  by exact ⟨293, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_297 (hc1 : Even 297) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 297 :=
  by exact absurd hc1 (by decide)
private theorem exists_298 (hc1 : Even 298) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 298 :=
  by exact ⟨293, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_299 (hc1 : Even 299) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 299 :=
  by exact absurd hc1 (by decide)
private theorem exists_300 (hc1 : Even 300) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 300 :=
  by exact ⟨293, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_301 (hc1 : Even 301) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 301 :=
  by exact absurd hc1 (by decide)
private theorem exists_302 (hc1 : Even 302) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 302 :=
  by exact ⟨271, 13, by norm_num, by norm_num, by decide⟩
private theorem exists_303 (hc1 : Even 303) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 303 :=
  by exact absurd hc1 (by decide)
private theorem exists_304 (hc1 : Even 304) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 304 :=
  by exact ⟨293, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_305 (hc1 : Even 305) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 305 :=
  by exact absurd hc1 (by decide)
private theorem exists_306 (hc1 : Even 306) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 306 :=
  by exact ⟨293, 31, by norm_num, by norm_num, by decide⟩
private theorem exists_307 (hc1 : Even 307) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 307 :=
  by exact absurd hc1 (by decide)
private theorem exists_308 (hc1 : Even 308) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 308 :=
  by exact ⟨277, 13, by norm_num, by norm_num, by decide⟩
private theorem exists_309 (hc1 : Even 309) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 309 :=
  by exact absurd hc1 (by decide)
private theorem exists_310 (hc1 : Even 310) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 310 :=
  by exact ⟨307, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_311 (hc1 : Even 311) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 311 :=
  by exact absurd hc1 (by decide)
private theorem exists_312 (hc1 : Even 312) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 312 :=
  by exact ⟨307, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_313 (hc1 : Even 313) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 313 :=
  by exact absurd hc1 (by decide)
private theorem exists_314 (hc1 : Even 314) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 314 :=
  by exact ⟨311, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_315 (hc1 : Even 315) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 315 :=
  by exact absurd hc1 (by decide)
private theorem exists_316 (hc1 : Even 316) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 316 :=
  by exact ⟨313, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_317 (hc1 : Even 317) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 317 :=
  by exact absurd hc1 (by decide)
private theorem exists_318 (hc1 : Even 318) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 318 :=
  by exact ⟨313, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_319 (hc1 : Even 319) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 319 :=
  by exact absurd hc1 (by decide)
private theorem exists_320 (hc1 : Even 320) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 320 :=
  by exact ⟨317, 3, by norm_num, by norm_num, by decide⟩

private theorem block_171_195 (n : ℕ) (hlo : 171 ≤ n) (hhi : n ≤ 195) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_171 h0
  · exact exists_172 h0
  · exact exists_173 h0
  · exact exists_174 h0
  · exact exists_175 h0
  · exact exists_176 h0
  · exact exists_177 h0
  · exact exists_178 h0
  · exact exists_179 h0
  · exact exists_180 h0
  · exact exists_181 h0
  · exact exists_182 h0
  · exact exists_183 h0
  · exact exists_184 h0
  · exact exists_185 h0
  · exact exists_186 h0
  · exact exists_187 h0
  · exact exists_188 h0
  · exact exists_189 h0
  · exact exists_190 h0
  · exact exists_191 h0
  · exact exists_192 h0
  · exact exists_193 h0
  · exact exists_194 h0
  · exact exists_195 h0
private theorem block_196_220 (n : ℕ) (hlo : 196 ≤ n) (hhi : n ≤ 220) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_196 h0
  · exact exists_197 h0
  · exact exists_198 h0
  · exact exists_199 h0
  · exact exists_200 h0
  · exact exists_201 h0
  · exact exists_202 h0
  · exact exists_203 h0
  · exact exists_204 h0
  · exact exists_205 h0
  · exact exists_206 h0
  · exact exists_207 h0
  · exact exists_208 h0
  · exact exists_209 h0
  · exact exists_210 h0
  · exact exists_211 h0
  · exact exists_212 h0
  · exact exists_213 h0
  · exact exists_214 h0
  · exact exists_215 h0
  · exact exists_216 h0
  · exact exists_217 h0
  · exact exists_218 h0
  · exact exists_219 h0
  · exact exists_220 h0
private theorem block_221_245 (n : ℕ) (hlo : 221 ≤ n) (hhi : n ≤ 245) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_221 h0
  · exact exists_222 h0
  · exact exists_223 h0
  · exact exists_224 h0
  · exact exists_225 h0
  · exact exists_226 h0
  · exact exists_227 h0
  · exact exists_228 h0
  · exact exists_229 h0
  · exact exists_230 h0
  · exact exists_231 h0
  · exact exists_232 h0
  · exact exists_233 h0
  · exact exists_234 h0
  · exact exists_235 h0
  · exact exists_236 h0
  · exact exists_237 h0
  · exact exists_238 h0
  · exact exists_239 h0
  · exact exists_240 h0
  · exact exists_241 h0
  · exact exists_242 h0
  · exact exists_243 h0
  · exact exists_244 h0
  · exact exists_245 h0
private theorem block_246_270 (n : ℕ) (hlo : 246 ≤ n) (hhi : n ≤ 270) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_246 h0
  · exact exists_247 h0
  · exact exists_248 h0
  · exact exists_249 h0
  · exact exists_250 h0
  · exact exists_251 h0
  · exact exists_252 h0
  · exact exists_253 h0
  · exact exists_254 h0
  · exact exists_255 h0
  · exact exists_256 h0
  · exact exists_257 h0
  · exact exists_258 h0
  · exact exists_259 h0
  · exact exists_260 h0
  · exact exists_261 h0
  · exact exists_262 h0
  · exact exists_263 h0
  · exact exists_264 h0
  · exact exists_265 h0
  · exact exists_266 h0
  · exact exists_267 h0
  · exact exists_268 h0
  · exact exists_269 h0
  · exact exists_270 h0
private theorem block_271_295 (n : ℕ) (hlo : 271 ≤ n) (hhi : n ≤ 295) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_271 h0
  · exact exists_272 h0
  · exact exists_273 h0
  · exact exists_274 h0
  · exact exists_275 h0
  · exact exists_276 h0
  · exact exists_277 h0
  · exact exists_278 h0
  · exact exists_279 h0
  · exact exists_280 h0
  · exact exists_281 h0
  · exact exists_282 h0
  · exact exists_283 h0
  · exact exists_284 h0
  · exact exists_285 h0
  · exact exists_286 h0
  · exact exists_287 h0
  · exact exists_288 h0
  · exact exists_289 h0
  · exact exists_290 h0
  · exact exists_291 h0
  · exact exists_292 h0
  · exact exists_293 h0
  · exact exists_294 h0
  · exact exists_295 h0
private theorem block_296_320 (n : ℕ) (hlo : 296 ≤ n) (hhi : n ≤ 320) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_296 h0
  · exact exists_297 h0
  · exact exists_298 h0
  · exact exists_299 h0
  · exact exists_300 h0
  · exact exists_301 h0
  · exact exists_302 h0
  · exact exists_303 h0
  · exact exists_304 h0
  · exact exists_305 h0
  · exact exists_306 h0
  · exact exists_307 h0
  · exact exists_308 h0
  · exact exists_309 h0
  · exact exists_310 h0
  · exact exists_311 h0
  · exact exists_312 h0
  · exact exists_313 h0
  · exact exists_314 h0
  · exact exists_315 h0
  · exact exists_316 h0
  · exact exists_317 h0
  · exact exists_318 h0
  · exact exists_319 h0
  · exact exists_320 h0

private theorem of_range (n : ℕ) (hlo : 171 ≤ n) (hN : n ≤ 320) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  rcases Nat.lt_or_ge n 196 with h196 | h196
  · exact block_171_195 n hlo (Nat.lt_succ_iff.mp h196) h0
  rcases Nat.lt_or_ge n 221 with h221 | h221
  · exact block_196_220 n h196 (Nat.lt_succ_iff.mp h221) h0
  rcases Nat.lt_or_ge n 246 with h246 | h246
  · exact block_221_245 n h221 (Nat.lt_succ_iff.mp h246) h0
  rcases Nat.lt_or_ge n 271 with h271 | h271
  · exact block_246_270 n h246 (Nat.lt_succ_iff.mp h271) h0
  rcases Nat.lt_or_ge n 296 with h296 | h296
  · exact block_271_295 n h271 (Nat.lt_succ_iff.mp h296) h0
  exact block_296_320 n h296 hN h0

def H1 : Prop := ∀ n : ℕ, 170 < n → n ≤ 320 → Even n → ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n

def H2 : Prop := ∀ n : ℕ, 320 < n → Even n → ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 171 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a391563_R2_H1_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 320
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a391563_R2_H1_R1_H2_R1
