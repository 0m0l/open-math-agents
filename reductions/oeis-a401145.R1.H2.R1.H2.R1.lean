import OMAReductions.R_oeis_a401145_R1_H2_R1
import Mathlib

/-
  Explicit witnesses for 202 ≤ n ≤ 500 of H2 of oeis-a401145.R1.H2.R1; odd n and n with 2n-1 or 3n-4 prime are contradictory.
  The leftover is the same statement for n > 500.
-/

namespace OMA.R_oeis_a401145_R1_H2_R1_H2_R1

private theorem exists_202 (he : Even 202) (h1 : ¬ Nat.Prime (2 * 202 - 1)) (h2 : ¬ Nat.Prime (3 * 202 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 202 ∧ Nat.Prime (202 + a * (202 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_203 (he : Even 203) (h1 : ¬ Nat.Prime (2 * 203 - 1)) (h2 : ¬ Nat.Prime (3 * 203 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 203 ∧ Nat.Prime (203 + a * (203 - a)) :=
  absurd he (by decide)
private theorem exists_204 (he : Even 204) (h1 : ¬ Nat.Prime (2 * 204 - 1)) (h2 : ¬ Nat.Prime (3 * 204 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 204 ∧ Nat.Prime (204 + a * (204 - a)) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_205 (he : Even 205) (h1 : ¬ Nat.Prime (2 * 205 - 1)) (h2 : ¬ Nat.Prime (3 * 205 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 205 ∧ Nat.Prime (205 + a * (205 - a)) :=
  absurd he (by decide)
private theorem exists_206 (he : Even 206) (h1 : ¬ Nat.Prime (2 * 206 - 1)) (h2 : ¬ Nat.Prime (3 * 206 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 206 ∧ Nat.Prime (206 + a * (206 - a)) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_207 (he : Even 207) (h1 : ¬ Nat.Prime (2 * 207 - 1)) (h2 : ¬ Nat.Prime (3 * 207 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 207 ∧ Nat.Prime (207 + a * (207 - a)) :=
  absurd he (by decide)
private theorem exists_208 (he : Even 208) (h1 : ¬ Nat.Prime (2 * 208 - 1)) (h2 : ¬ Nat.Prime (3 * 208 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 208 ∧ Nat.Prime (208 + a * (208 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_209 (he : Even 209) (h1 : ¬ Nat.Prime (2 * 209 - 1)) (h2 : ¬ Nat.Prime (3 * 209 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 209 ∧ Nat.Prime (209 + a * (209 - a)) :=
  absurd he (by decide)
private theorem exists_210 (he : Even 210) (h1 : ¬ Nat.Prime (2 * 210 - 1)) (h2 : ¬ Nat.Prime (3 * 210 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 210 ∧ Nat.Prime (210 + a * (210 - a)) :=
  absurd (by norm_num) h1
private theorem exists_211 (he : Even 211) (h1 : ¬ Nat.Prime (2 * 211 - 1)) (h2 : ¬ Nat.Prime (3 * 211 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 211 ∧ Nat.Prime (211 + a * (211 - a)) :=
  absurd he (by decide)
private theorem exists_212 (he : Even 212) (h1 : ¬ Nat.Prime (2 * 212 - 1)) (h2 : ¬ Nat.Prime (3 * 212 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 212 ∧ Nat.Prime (212 + a * (212 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_213 (he : Even 213) (h1 : ¬ Nat.Prime (2 * 213 - 1)) (h2 : ¬ Nat.Prime (3 * 213 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 213 ∧ Nat.Prime (213 + a * (213 - a)) :=
  absurd he (by decide)
private theorem exists_214 (he : Even 214) (h1 : ¬ Nat.Prime (2 * 214 - 1)) (h2 : ¬ Nat.Prime (3 * 214 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 214 ∧ Nat.Prime (214 + a * (214 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_215 (he : Even 215) (h1 : ¬ Nat.Prime (2 * 215 - 1)) (h2 : ¬ Nat.Prime (3 * 215 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 215 ∧ Nat.Prime (215 + a * (215 - a)) :=
  absurd he (by decide)
private theorem exists_216 (he : Even 216) (h1 : ¬ Nat.Prime (2 * 216 - 1)) (h2 : ¬ Nat.Prime (3 * 216 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 216 ∧ Nat.Prime (216 + a * (216 - a)) :=
  absurd (by norm_num) h1
private theorem exists_217 (he : Even 217) (h1 : ¬ Nat.Prime (2 * 217 - 1)) (h2 : ¬ Nat.Prime (3 * 217 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 217 ∧ Nat.Prime (217 + a * (217 - a)) :=
  absurd he (by decide)
private theorem exists_218 (he : Even 218) (h1 : ¬ Nat.Prime (2 * 218 - 1)) (h2 : ¬ Nat.Prime (3 * 218 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 218 ∧ Nat.Prime (218 + a * (218 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_219 (he : Even 219) (h1 : ¬ Nat.Prime (2 * 219 - 1)) (h2 : ¬ Nat.Prime (3 * 219 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 219 ∧ Nat.Prime (219 + a * (219 - a)) :=
  absurd he (by decide)
private theorem exists_220 (he : Even 220) (h1 : ¬ Nat.Prime (2 * 220 - 1)) (h2 : ¬ Nat.Prime (3 * 220 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 220 ∧ Nat.Prime (220 + a * (220 - a)) :=
  absurd (by norm_num) h1
private theorem exists_221 (he : Even 221) (h1 : ¬ Nat.Prime (2 * 221 - 1)) (h2 : ¬ Nat.Prime (3 * 221 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 221 ∧ Nat.Prime (221 + a * (221 - a)) :=
  absurd he (by decide)
private theorem exists_222 (he : Even 222) (h1 : ¬ Nat.Prime (2 * 222 - 1)) (h2 : ¬ Nat.Prime (3 * 222 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 222 ∧ Nat.Prime (222 + a * (222 - a)) :=
  absurd (by norm_num) h1
private theorem exists_223 (he : Even 223) (h1 : ¬ Nat.Prime (2 * 223 - 1)) (h2 : ¬ Nat.Prime (3 * 223 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 223 ∧ Nat.Prime (223 + a * (223 - a)) :=
  absurd he (by decide)
private theorem exists_224 (he : Even 224) (h1 : ¬ Nat.Prime (2 * 224 - 1)) (h2 : ¬ Nat.Prime (3 * 224 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 224 ∧ Nat.Prime (224 + a * (224 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_225 (he : Even 225) (h1 : ¬ Nat.Prime (2 * 225 - 1)) (h2 : ¬ Nat.Prime (3 * 225 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 225 ∧ Nat.Prime (225 + a * (225 - a)) :=
  absurd he (by decide)
private theorem exists_226 (he : Even 226) (h1 : ¬ Nat.Prime (2 * 226 - 1)) (h2 : ¬ Nat.Prime (3 * 226 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 226 ∧ Nat.Prime (226 + a * (226 - a)) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_227 (he : Even 227) (h1 : ¬ Nat.Prime (2 * 227 - 1)) (h2 : ¬ Nat.Prime (3 * 227 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 227 ∧ Nat.Prime (227 + a * (227 - a)) :=
  absurd he (by decide)
private theorem exists_228 (he : Even 228) (h1 : ¬ Nat.Prime (2 * 228 - 1)) (h2 : ¬ Nat.Prime (3 * 228 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 228 ∧ Nat.Prime (228 + a * (228 - a)) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_229 (he : Even 229) (h1 : ¬ Nat.Prime (2 * 229 - 1)) (h2 : ¬ Nat.Prime (3 * 229 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 229 ∧ Nat.Prime (229 + a * (229 - a)) :=
  absurd he (by decide)
private theorem exists_230 (he : Even 230) (h1 : ¬ Nat.Prime (2 * 230 - 1)) (h2 : ¬ Nat.Prime (3 * 230 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 230 ∧ Nat.Prime (230 + a * (230 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_231 (he : Even 231) (h1 : ¬ Nat.Prime (2 * 231 - 1)) (h2 : ¬ Nat.Prime (3 * 231 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 231 ∧ Nat.Prime (231 + a * (231 - a)) :=
  absurd he (by decide)
private theorem exists_232 (he : Even 232) (h1 : ¬ Nat.Prime (2 * 232 - 1)) (h2 : ¬ Nat.Prime (3 * 232 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 232 ∧ Nat.Prime (232 + a * (232 - a)) :=
  absurd (by norm_num) h1
private theorem exists_233 (he : Even 233) (h1 : ¬ Nat.Prime (2 * 233 - 1)) (h2 : ¬ Nat.Prime (3 * 233 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 233 ∧ Nat.Prime (233 + a * (233 - a)) :=
  absurd he (by decide)
private theorem exists_234 (he : Even 234) (h1 : ¬ Nat.Prime (2 * 234 - 1)) (h2 : ¬ Nat.Prime (3 * 234 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 234 ∧ Nat.Prime (234 + a * (234 - a)) :=
  absurd (by norm_num) h1
private theorem exists_235 (he : Even 235) (h1 : ¬ Nat.Prime (2 * 235 - 1)) (h2 : ¬ Nat.Prime (3 * 235 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 235 ∧ Nat.Prime (235 + a * (235 - a)) :=
  absurd he (by decide)
private theorem exists_236 (he : Even 236) (h1 : ¬ Nat.Prime (2 * 236 - 1)) (h2 : ¬ Nat.Prime (3 * 236 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 236 ∧ Nat.Prime (236 + a * (236 - a)) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_237 (he : Even 237) (h1 : ¬ Nat.Prime (2 * 237 - 1)) (h2 : ¬ Nat.Prime (3 * 237 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 237 ∧ Nat.Prime (237 + a * (237 - a)) :=
  absurd he (by decide)
private theorem exists_238 (he : Even 238) (h1 : ¬ Nat.Prime (2 * 238 - 1)) (h2 : ¬ Nat.Prime (3 * 238 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 238 ∧ Nat.Prime (238 + a * (238 - a)) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_239 (he : Even 239) (h1 : ¬ Nat.Prime (2 * 239 - 1)) (h2 : ¬ Nat.Prime (3 * 239 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 239 ∧ Nat.Prime (239 + a * (239 - a)) :=
  absurd he (by decide)
private theorem exists_240 (he : Even 240) (h1 : ¬ Nat.Prime (2 * 240 - 1)) (h2 : ¬ Nat.Prime (3 * 240 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 240 ∧ Nat.Prime (240 + a * (240 - a)) :=
  absurd (by norm_num) h1
private theorem exists_241 (he : Even 241) (h1 : ¬ Nat.Prime (2 * 241 - 1)) (h2 : ¬ Nat.Prime (3 * 241 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 241 ∧ Nat.Prime (241 + a * (241 - a)) :=
  absurd he (by decide)
private theorem exists_242 (he : Even 242) (h1 : ¬ Nat.Prime (2 * 242 - 1)) (h2 : ¬ Nat.Prime (3 * 242 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 242 ∧ Nat.Prime (242 + a * (242 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_243 (he : Even 243) (h1 : ¬ Nat.Prime (2 * 243 - 1)) (h2 : ¬ Nat.Prime (3 * 243 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 243 ∧ Nat.Prime (243 + a * (243 - a)) :=
  absurd he (by decide)
private theorem exists_244 (he : Even 244) (h1 : ¬ Nat.Prime (2 * 244 - 1)) (h2 : ¬ Nat.Prime (3 * 244 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 244 ∧ Nat.Prime (244 + a * (244 - a)) :=
  absurd (by norm_num) h1
private theorem exists_245 (he : Even 245) (h1 : ¬ Nat.Prime (2 * 245 - 1)) (h2 : ¬ Nat.Prime (3 * 245 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 245 ∧ Nat.Prime (245 + a * (245 - a)) :=
  absurd he (by decide)
private theorem exists_246 (he : Even 246) (h1 : ¬ Nat.Prime (2 * 246 - 1)) (h2 : ¬ Nat.Prime (3 * 246 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 246 ∧ Nat.Prime (246 + a * (246 - a)) :=
  absurd (by norm_num) h1
private theorem exists_247 (he : Even 247) (h1 : ¬ Nat.Prime (2 * 247 - 1)) (h2 : ¬ Nat.Prime (3 * 247 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 247 ∧ Nat.Prime (247 + a * (247 - a)) :=
  absurd he (by decide)
private theorem exists_248 (he : Even 248) (h1 : ¬ Nat.Prime (2 * 248 - 1)) (h2 : ¬ Nat.Prime (3 * 248 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 248 ∧ Nat.Prime (248 + a * (248 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_249 (he : Even 249) (h1 : ¬ Nat.Prime (2 * 249 - 1)) (h2 : ¬ Nat.Prime (3 * 249 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 249 ∧ Nat.Prime (249 + a * (249 - a)) :=
  absurd he (by decide)
private theorem exists_250 (he : Even 250) (h1 : ¬ Nat.Prime (2 * 250 - 1)) (h2 : ¬ Nat.Prime (3 * 250 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 250 ∧ Nat.Prime (250 + a * (250 - a)) :=
  absurd (by norm_num) h1
private theorem exists_251 (he : Even 251) (h1 : ¬ Nat.Prime (2 * 251 - 1)) (h2 : ¬ Nat.Prime (3 * 251 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 251 ∧ Nat.Prime (251 + a * (251 - a)) :=
  absurd he (by decide)
private theorem exists_252 (he : Even 252) (h1 : ¬ Nat.Prime (2 * 252 - 1)) (h2 : ¬ Nat.Prime (3 * 252 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 252 ∧ Nat.Prime (252 + a * (252 - a)) :=
  absurd (by norm_num) h1
private theorem exists_253 (he : Even 253) (h1 : ¬ Nat.Prime (2 * 253 - 1)) (h2 : ¬ Nat.Prime (3 * 253 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 253 ∧ Nat.Prime (253 + a * (253 - a)) :=
  absurd he (by decide)
private theorem exists_254 (he : Even 254) (h1 : ¬ Nat.Prime (2 * 254 - 1)) (h2 : ¬ Nat.Prime (3 * 254 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 254 ∧ Nat.Prime (254 + a * (254 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_255 (he : Even 255) (h1 : ¬ Nat.Prime (2 * 255 - 1)) (h2 : ¬ Nat.Prime (3 * 255 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 255 ∧ Nat.Prime (255 + a * (255 - a)) :=
  absurd he (by decide)
private theorem exists_256 (he : Even 256) (h1 : ¬ Nat.Prime (2 * 256 - 1)) (h2 : ¬ Nat.Prime (3 * 256 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 256 ∧ Nat.Prime (256 + a * (256 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_257 (he : Even 257) (h1 : ¬ Nat.Prime (2 * 257 - 1)) (h2 : ¬ Nat.Prime (3 * 257 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 257 ∧ Nat.Prime (257 + a * (257 - a)) :=
  absurd he (by decide)
private theorem exists_258 (he : Even 258) (h1 : ¬ Nat.Prime (2 * 258 - 1)) (h2 : ¬ Nat.Prime (3 * 258 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 258 ∧ Nat.Prime (258 + a * (258 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_259 (he : Even 259) (h1 : ¬ Nat.Prime (2 * 259 - 1)) (h2 : ¬ Nat.Prime (3 * 259 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 259 ∧ Nat.Prime (259 + a * (259 - a)) :=
  absurd he (by decide)
private theorem exists_260 (he : Even 260) (h1 : ¬ Nat.Prime (2 * 260 - 1)) (h2 : ¬ Nat.Prime (3 * 260 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 260 ∧ Nat.Prime (260 + a * (260 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_261 (he : Even 261) (h1 : ¬ Nat.Prime (2 * 261 - 1)) (h2 : ¬ Nat.Prime (3 * 261 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 261 ∧ Nat.Prime (261 + a * (261 - a)) :=
  absurd he (by decide)
private theorem exists_262 (he : Even 262) (h1 : ¬ Nat.Prime (2 * 262 - 1)) (h2 : ¬ Nat.Prime (3 * 262 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 262 ∧ Nat.Prime (262 + a * (262 - a)) :=
  absurd (by norm_num) h1
private theorem exists_263 (he : Even 263) (h1 : ¬ Nat.Prime (2 * 263 - 1)) (h2 : ¬ Nat.Prime (3 * 263 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 263 ∧ Nat.Prime (263 + a * (263 - a)) :=
  absurd he (by decide)
private theorem exists_264 (he : Even 264) (h1 : ¬ Nat.Prime (2 * 264 - 1)) (h2 : ¬ Nat.Prime (3 * 264 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 264 ∧ Nat.Prime (264 + a * (264 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_265 (he : Even 265) (h1 : ¬ Nat.Prime (2 * 265 - 1)) (h2 : ¬ Nat.Prime (3 * 265 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 265 ∧ Nat.Prime (265 + a * (265 - a)) :=
  absurd he (by decide)
private theorem exists_266 (he : Even 266) (h1 : ¬ Nat.Prime (2 * 266 - 1)) (h2 : ¬ Nat.Prime (3 * 266 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 266 ∧ Nat.Prime (266 + a * (266 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_267 (he : Even 267) (h1 : ¬ Nat.Prime (2 * 267 - 1)) (h2 : ¬ Nat.Prime (3 * 267 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 267 ∧ Nat.Prime (267 + a * (267 - a)) :=
  absurd he (by decide)
private theorem exists_268 (he : Even 268) (h1 : ¬ Nat.Prime (2 * 268 - 1)) (h2 : ¬ Nat.Prime (3 * 268 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 268 ∧ Nat.Prime (268 + a * (268 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_269 (he : Even 269) (h1 : ¬ Nat.Prime (2 * 269 - 1)) (h2 : ¬ Nat.Prime (3 * 269 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 269 ∧ Nat.Prime (269 + a * (269 - a)) :=
  absurd he (by decide)
private theorem exists_270 (he : Even 270) (h1 : ¬ Nat.Prime (2 * 270 - 1)) (h2 : ¬ Nat.Prime (3 * 270 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 270 ∧ Nat.Prime (270 + a * (270 - a)) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_271 (he : Even 271) (h1 : ¬ Nat.Prime (2 * 271 - 1)) (h2 : ¬ Nat.Prime (3 * 271 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 271 ∧ Nat.Prime (271 + a * (271 - a)) :=
  absurd he (by decide)
private theorem exists_272 (he : Even 272) (h1 : ¬ Nat.Prime (2 * 272 - 1)) (h2 : ¬ Nat.Prime (3 * 272 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 272 ∧ Nat.Prime (272 + a * (272 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_273 (he : Even 273) (h1 : ¬ Nat.Prime (2 * 273 - 1)) (h2 : ¬ Nat.Prime (3 * 273 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 273 ∧ Nat.Prime (273 + a * (273 - a)) :=
  absurd he (by decide)
private theorem exists_274 (he : Even 274) (h1 : ¬ Nat.Prime (2 * 274 - 1)) (h2 : ¬ Nat.Prime (3 * 274 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 274 ∧ Nat.Prime (274 + a * (274 - a)) :=
  absurd (by norm_num) h1
private theorem exists_275 (he : Even 275) (h1 : ¬ Nat.Prime (2 * 275 - 1)) (h2 : ¬ Nat.Prime (3 * 275 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 275 ∧ Nat.Prime (275 + a * (275 - a)) :=
  absurd he (by decide)
private theorem exists_276 (he : Even 276) (h1 : ¬ Nat.Prime (2 * 276 - 1)) (h2 : ¬ Nat.Prime (3 * 276 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 276 ∧ Nat.Prime (276 + a * (276 - a)) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_277 (he : Even 277) (h1 : ¬ Nat.Prime (2 * 277 - 1)) (h2 : ¬ Nat.Prime (3 * 277 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 277 ∧ Nat.Prime (277 + a * (277 - a)) :=
  absurd he (by decide)
private theorem exists_278 (he : Even 278) (h1 : ¬ Nat.Prime (2 * 278 - 1)) (h2 : ¬ Nat.Prime (3 * 278 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 278 ∧ Nat.Prime (278 + a * (278 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_279 (he : Even 279) (h1 : ¬ Nat.Prime (2 * 279 - 1)) (h2 : ¬ Nat.Prime (3 * 279 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 279 ∧ Nat.Prime (279 + a * (279 - a)) :=
  absurd he (by decide)
private theorem exists_280 (he : Even 280) (h1 : ¬ Nat.Prime (2 * 280 - 1)) (h2 : ¬ Nat.Prime (3 * 280 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 280 ∧ Nat.Prime (280 + a * (280 - a)) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_281 (he : Even 281) (h1 : ¬ Nat.Prime (2 * 281 - 1)) (h2 : ¬ Nat.Prime (3 * 281 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 281 ∧ Nat.Prime (281 + a * (281 - a)) :=
  absurd he (by decide)
private theorem exists_282 (he : Even 282) (h1 : ¬ Nat.Prime (2 * 282 - 1)) (h2 : ¬ Nat.Prime (3 * 282 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 282 ∧ Nat.Prime (282 + a * (282 - a)) :=
  absurd (by norm_num) h1
private theorem exists_283 (he : Even 283) (h1 : ¬ Nat.Prime (2 * 283 - 1)) (h2 : ¬ Nat.Prime (3 * 283 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 283 ∧ Nat.Prime (283 + a * (283 - a)) :=
  absurd he (by decide)
private theorem exists_284 (he : Even 284) (h1 : ¬ Nat.Prime (2 * 284 - 1)) (h2 : ¬ Nat.Prime (3 * 284 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 284 ∧ Nat.Prime (284 + a * (284 - a)) :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_285 (he : Even 285) (h1 : ¬ Nat.Prime (2 * 285 - 1)) (h2 : ¬ Nat.Prime (3 * 285 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 285 ∧ Nat.Prime (285 + a * (285 - a)) :=
  absurd he (by decide)
private theorem exists_286 (he : Even 286) (h1 : ¬ Nat.Prime (2 * 286 - 1)) (h2 : ¬ Nat.Prime (3 * 286 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 286 ∧ Nat.Prime (286 + a * (286 - a)) :=
  absurd (by norm_num) h1
private theorem exists_287 (he : Even 287) (h1 : ¬ Nat.Prime (2 * 287 - 1)) (h2 : ¬ Nat.Prime (3 * 287 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 287 ∧ Nat.Prime (287 + a * (287 - a)) :=
  absurd he (by decide)
private theorem exists_288 (he : Even 288) (h1 : ¬ Nat.Prime (2 * 288 - 1)) (h2 : ¬ Nat.Prime (3 * 288 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 288 ∧ Nat.Prime (288 + a * (288 - a)) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_289 (he : Even 289) (h1 : ¬ Nat.Prime (2 * 289 - 1)) (h2 : ¬ Nat.Prime (3 * 289 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 289 ∧ Nat.Prime (289 + a * (289 - a)) :=
  absurd he (by decide)
private theorem exists_290 (he : Even 290) (h1 : ¬ Nat.Prime (2 * 290 - 1)) (h2 : ¬ Nat.Prime (3 * 290 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 290 ∧ Nat.Prime (290 + a * (290 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_291 (he : Even 291) (h1 : ¬ Nat.Prime (2 * 291 - 1)) (h2 : ¬ Nat.Prime (3 * 291 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 291 ∧ Nat.Prime (291 + a * (291 - a)) :=
  absurd he (by decide)
private theorem exists_292 (he : Even 292) (h1 : ¬ Nat.Prime (2 * 292 - 1)) (h2 : ¬ Nat.Prime (3 * 292 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 292 ∧ Nat.Prime (292 + a * (292 - a)) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_293 (he : Even 293) (h1 : ¬ Nat.Prime (2 * 293 - 1)) (h2 : ¬ Nat.Prime (3 * 293 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 293 ∧ Nat.Prime (293 + a * (293 - a)) :=
  absurd he (by decide)
private theorem exists_294 (he : Even 294) (h1 : ¬ Nat.Prime (2 * 294 - 1)) (h2 : ¬ Nat.Prime (3 * 294 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 294 ∧ Nat.Prime (294 + a * (294 - a)) :=
  absurd (by norm_num) h1
private theorem exists_295 (he : Even 295) (h1 : ¬ Nat.Prime (2 * 295 - 1)) (h2 : ¬ Nat.Prime (3 * 295 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 295 ∧ Nat.Prime (295 + a * (295 - a)) :=
  absurd he (by decide)
private theorem exists_296 (he : Even 296) (h1 : ¬ Nat.Prime (2 * 296 - 1)) (h2 : ¬ Nat.Prime (3 * 296 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 296 ∧ Nat.Prime (296 + a * (296 - a)) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_297 (he : Even 297) (h1 : ¬ Nat.Prime (2 * 297 - 1)) (h2 : ¬ Nat.Prime (3 * 297 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 297 ∧ Nat.Prime (297 + a * (297 - a)) :=
  absurd he (by decide)
private theorem exists_298 (he : Even 298) (h1 : ¬ Nat.Prime (2 * 298 - 1)) (h2 : ¬ Nat.Prime (3 * 298 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 298 ∧ Nat.Prime (298 + a * (298 - a)) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_299 (he : Even 299) (h1 : ¬ Nat.Prime (2 * 299 - 1)) (h2 : ¬ Nat.Prime (3 * 299 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 299 ∧ Nat.Prime (299 + a * (299 - a)) :=
  absurd he (by decide)
private theorem exists_300 (he : Even 300) (h1 : ¬ Nat.Prime (2 * 300 - 1)) (h2 : ¬ Nat.Prime (3 * 300 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 300 ∧ Nat.Prime (300 + a * (300 - a)) :=
  absurd (by norm_num) h1
private theorem exists_301 (he : Even 301) (h1 : ¬ Nat.Prime (2 * 301 - 1)) (h2 : ¬ Nat.Prime (3 * 301 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 301 ∧ Nat.Prime (301 + a * (301 - a)) :=
  absurd he (by decide)
private theorem exists_302 (he : Even 302) (h1 : ¬ Nat.Prime (2 * 302 - 1)) (h2 : ¬ Nat.Prime (3 * 302 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 302 ∧ Nat.Prime (302 + a * (302 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_303 (he : Even 303) (h1 : ¬ Nat.Prime (2 * 303 - 1)) (h2 : ¬ Nat.Prime (3 * 303 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 303 ∧ Nat.Prime (303 + a * (303 - a)) :=
  absurd he (by decide)
private theorem exists_304 (he : Even 304) (h1 : ¬ Nat.Prime (2 * 304 - 1)) (h2 : ¬ Nat.Prime (3 * 304 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 304 ∧ Nat.Prime (304 + a * (304 - a)) :=
  absurd (by norm_num) h1
private theorem exists_305 (he : Even 305) (h1 : ¬ Nat.Prime (2 * 305 - 1)) (h2 : ¬ Nat.Prime (3 * 305 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 305 ∧ Nat.Prime (305 + a * (305 - a)) :=
  absurd he (by decide)
private theorem exists_306 (he : Even 306) (h1 : ¬ Nat.Prime (2 * 306 - 1)) (h2 : ¬ Nat.Prime (3 * 306 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 306 ∧ Nat.Prime (306 + a * (306 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_307 (he : Even 307) (h1 : ¬ Nat.Prime (2 * 307 - 1)) (h2 : ¬ Nat.Prime (3 * 307 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 307 ∧ Nat.Prime (307 + a * (307 - a)) :=
  absurd he (by decide)
private theorem exists_308 (he : Even 308) (h1 : ¬ Nat.Prime (2 * 308 - 1)) (h2 : ¬ Nat.Prime (3 * 308 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 308 ∧ Nat.Prime (308 + a * (308 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_309 (he : Even 309) (h1 : ¬ Nat.Prime (2 * 309 - 1)) (h2 : ¬ Nat.Prime (3 * 309 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 309 ∧ Nat.Prime (309 + a * (309 - a)) :=
  absurd he (by decide)
private theorem exists_310 (he : Even 310) (h1 : ¬ Nat.Prime (2 * 310 - 1)) (h2 : ¬ Nat.Prime (3 * 310 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 310 ∧ Nat.Prime (310 + a * (310 - a)) :=
  absurd (by norm_num) h1
private theorem exists_311 (he : Even 311) (h1 : ¬ Nat.Prime (2 * 311 - 1)) (h2 : ¬ Nat.Prime (3 * 311 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 311 ∧ Nat.Prime (311 + a * (311 - a)) :=
  absurd he (by decide)
private theorem exists_312 (he : Even 312) (h1 : ¬ Nat.Prime (2 * 312 - 1)) (h2 : ¬ Nat.Prime (3 * 312 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 312 ∧ Nat.Prime (312 + a * (312 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_313 (he : Even 313) (h1 : ¬ Nat.Prime (2 * 313 - 1)) (h2 : ¬ Nat.Prime (3 * 313 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 313 ∧ Nat.Prime (313 + a * (313 - a)) :=
  absurd he (by decide)
private theorem exists_314 (he : Even 314) (h1 : ¬ Nat.Prime (2 * 314 - 1)) (h2 : ¬ Nat.Prime (3 * 314 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 314 ∧ Nat.Prime (314 + a * (314 - a)) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_315 (he : Even 315) (h1 : ¬ Nat.Prime (2 * 315 - 1)) (h2 : ¬ Nat.Prime (3 * 315 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 315 ∧ Nat.Prime (315 + a * (315 - a)) :=
  absurd he (by decide)
private theorem exists_316 (he : Even 316) (h1 : ¬ Nat.Prime (2 * 316 - 1)) (h2 : ¬ Nat.Prime (3 * 316 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 316 ∧ Nat.Prime (316 + a * (316 - a)) :=
  absurd (by norm_num) h1
private theorem exists_317 (he : Even 317) (h1 : ¬ Nat.Prime (2 * 317 - 1)) (h2 : ¬ Nat.Prime (3 * 317 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 317 ∧ Nat.Prime (317 + a * (317 - a)) :=
  absurd he (by decide)
private theorem exists_318 (he : Even 318) (h1 : ¬ Nat.Prime (2 * 318 - 1)) (h2 : ¬ Nat.Prime (3 * 318 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 318 ∧ Nat.Prime (318 + a * (318 - a)) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_319 (he : Even 319) (h1 : ¬ Nat.Prime (2 * 319 - 1)) (h2 : ¬ Nat.Prime (3 * 319 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 319 ∧ Nat.Prime (319 + a * (319 - a)) :=
  absurd he (by decide)
private theorem exists_320 (he : Even 320) (h1 : ¬ Nat.Prime (2 * 320 - 1)) (h2 : ¬ Nat.Prime (3 * 320 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 320 ∧ Nat.Prime (320 + a * (320 - a)) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_321 (he : Even 321) (h1 : ¬ Nat.Prime (2 * 321 - 1)) (h2 : ¬ Nat.Prime (3 * 321 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 321 ∧ Nat.Prime (321 + a * (321 - a)) :=
  absurd he (by decide)
private theorem exists_322 (he : Even 322) (h1 : ¬ Nat.Prime (2 * 322 - 1)) (h2 : ¬ Nat.Prime (3 * 322 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 322 ∧ Nat.Prime (322 + a * (322 - a)) :=
  absurd (by norm_num) h1
private theorem exists_323 (he : Even 323) (h1 : ¬ Nat.Prime (2 * 323 - 1)) (h2 : ¬ Nat.Prime (3 * 323 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 323 ∧ Nat.Prime (323 + a * (323 - a)) :=
  absurd he (by decide)
private theorem exists_324 (he : Even 324) (h1 : ¬ Nat.Prime (2 * 324 - 1)) (h2 : ¬ Nat.Prime (3 * 324 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 324 ∧ Nat.Prime (324 + a * (324 - a)) :=
  absurd (by norm_num) h1
private theorem exists_325 (he : Even 325) (h1 : ¬ Nat.Prime (2 * 325 - 1)) (h2 : ¬ Nat.Prime (3 * 325 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 325 ∧ Nat.Prime (325 + a * (325 - a)) :=
  absurd he (by decide)
private theorem exists_326 (he : Even 326) (h1 : ¬ Nat.Prime (2 * 326 - 1)) (h2 : ¬ Nat.Prime (3 * 326 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 326 ∧ Nat.Prime (326 + a * (326 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_327 (he : Even 327) (h1 : ¬ Nat.Prime (2 * 327 - 1)) (h2 : ¬ Nat.Prime (3 * 327 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 327 ∧ Nat.Prime (327 + a * (327 - a)) :=
  absurd he (by decide)
private theorem exists_328 (he : Even 328) (h1 : ¬ Nat.Prime (2 * 328 - 1)) (h2 : ¬ Nat.Prime (3 * 328 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 328 ∧ Nat.Prime (328 + a * (328 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_329 (he : Even 329) (h1 : ¬ Nat.Prime (2 * 329 - 1)) (h2 : ¬ Nat.Prime (3 * 329 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 329 ∧ Nat.Prime (329 + a * (329 - a)) :=
  absurd he (by decide)
private theorem exists_330 (he : Even 330) (h1 : ¬ Nat.Prime (2 * 330 - 1)) (h2 : ¬ Nat.Prime (3 * 330 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 330 ∧ Nat.Prime (330 + a * (330 - a)) :=
  absurd (by norm_num) h1
private theorem exists_331 (he : Even 331) (h1 : ¬ Nat.Prime (2 * 331 - 1)) (h2 : ¬ Nat.Prime (3 * 331 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 331 ∧ Nat.Prime (331 + a * (331 - a)) :=
  absurd he (by decide)
private theorem exists_332 (he : Even 332) (h1 : ¬ Nat.Prime (2 * 332 - 1)) (h2 : ¬ Nat.Prime (3 * 332 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 332 ∧ Nat.Prime (332 + a * (332 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_333 (he : Even 333) (h1 : ¬ Nat.Prime (2 * 333 - 1)) (h2 : ¬ Nat.Prime (3 * 333 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 333 ∧ Nat.Prime (333 + a * (333 - a)) :=
  absurd he (by decide)
private theorem exists_334 (he : Even 334) (h1 : ¬ Nat.Prime (2 * 334 - 1)) (h2 : ¬ Nat.Prime (3 * 334 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 334 ∧ Nat.Prime (334 + a * (334 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_335 (he : Even 335) (h1 : ¬ Nat.Prime (2 * 335 - 1)) (h2 : ¬ Nat.Prime (3 * 335 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 335 ∧ Nat.Prime (335 + a * (335 - a)) :=
  absurd he (by decide)
private theorem exists_336 (he : Even 336) (h1 : ¬ Nat.Prime (2 * 336 - 1)) (h2 : ¬ Nat.Prime (3 * 336 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 336 ∧ Nat.Prime (336 + a * (336 - a)) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_337 (he : Even 337) (h1 : ¬ Nat.Prime (2 * 337 - 1)) (h2 : ¬ Nat.Prime (3 * 337 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 337 ∧ Nat.Prime (337 + a * (337 - a)) :=
  absurd he (by decide)
private theorem exists_338 (he : Even 338) (h1 : ¬ Nat.Prime (2 * 338 - 1)) (h2 : ¬ Nat.Prime (3 * 338 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 338 ∧ Nat.Prime (338 + a * (338 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_339 (he : Even 339) (h1 : ¬ Nat.Prime (2 * 339 - 1)) (h2 : ¬ Nat.Prime (3 * 339 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 339 ∧ Nat.Prime (339 + a * (339 - a)) :=
  absurd he (by decide)
private theorem exists_340 (he : Even 340) (h1 : ¬ Nat.Prime (2 * 340 - 1)) (h2 : ¬ Nat.Prime (3 * 340 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 340 ∧ Nat.Prime (340 + a * (340 - a)) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_341 (he : Even 341) (h1 : ¬ Nat.Prime (2 * 341 - 1)) (h2 : ¬ Nat.Prime (3 * 341 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 341 ∧ Nat.Prime (341 + a * (341 - a)) :=
  absurd he (by decide)
private theorem exists_342 (he : Even 342) (h1 : ¬ Nat.Prime (2 * 342 - 1)) (h2 : ¬ Nat.Prime (3 * 342 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 342 ∧ Nat.Prime (342 + a * (342 - a)) :=
  absurd (by norm_num) h1
private theorem exists_343 (he : Even 343) (h1 : ¬ Nat.Prime (2 * 343 - 1)) (h2 : ¬ Nat.Prime (3 * 343 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 343 ∧ Nat.Prime (343 + a * (343 - a)) :=
  absurd he (by decide)
private theorem exists_344 (he : Even 344) (h1 : ¬ Nat.Prime (2 * 344 - 1)) (h2 : ¬ Nat.Prime (3 * 344 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 344 ∧ Nat.Prime (344 + a * (344 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_345 (he : Even 345) (h1 : ¬ Nat.Prime (2 * 345 - 1)) (h2 : ¬ Nat.Prime (3 * 345 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 345 ∧ Nat.Prime (345 + a * (345 - a)) :=
  absurd he (by decide)
private theorem exists_346 (he : Even 346) (h1 : ¬ Nat.Prime (2 * 346 - 1)) (h2 : ¬ Nat.Prime (3 * 346 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 346 ∧ Nat.Prime (346 + a * (346 - a)) :=
  absurd (by norm_num) h1
private theorem exists_347 (he : Even 347) (h1 : ¬ Nat.Prime (2 * 347 - 1)) (h2 : ¬ Nat.Prime (3 * 347 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 347 ∧ Nat.Prime (347 + a * (347 - a)) :=
  absurd he (by decide)
private theorem exists_348 (he : Even 348) (h1 : ¬ Nat.Prime (2 * 348 - 1)) (h2 : ¬ Nat.Prime (3 * 348 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 348 ∧ Nat.Prime (348 + a * (348 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_349 (he : Even 349) (h1 : ¬ Nat.Prime (2 * 349 - 1)) (h2 : ¬ Nat.Prime (3 * 349 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 349 ∧ Nat.Prime (349 + a * (349 - a)) :=
  absurd he (by decide)
private theorem exists_350 (he : Even 350) (h1 : ¬ Nat.Prime (2 * 350 - 1)) (h2 : ¬ Nat.Prime (3 * 350 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 350 ∧ Nat.Prime (350 + a * (350 - a)) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_351 (he : Even 351) (h1 : ¬ Nat.Prime (2 * 351 - 1)) (h2 : ¬ Nat.Prime (3 * 351 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 351 ∧ Nat.Prime (351 + a * (351 - a)) :=
  absurd he (by decide)
private theorem exists_352 (he : Even 352) (h1 : ¬ Nat.Prime (2 * 352 - 1)) (h2 : ¬ Nat.Prime (3 * 352 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 352 ∧ Nat.Prime (352 + a * (352 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_353 (he : Even 353) (h1 : ¬ Nat.Prime (2 * 353 - 1)) (h2 : ¬ Nat.Prime (3 * 353 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 353 ∧ Nat.Prime (353 + a * (353 - a)) :=
  absurd he (by decide)
private theorem exists_354 (he : Even 354) (h1 : ¬ Nat.Prime (2 * 354 - 1)) (h2 : ¬ Nat.Prime (3 * 354 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 354 ∧ Nat.Prime (354 + a * (354 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_355 (he : Even 355) (h1 : ¬ Nat.Prime (2 * 355 - 1)) (h2 : ¬ Nat.Prime (3 * 355 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 355 ∧ Nat.Prime (355 + a * (355 - a)) :=
  absurd he (by decide)
private theorem exists_356 (he : Even 356) (h1 : ¬ Nat.Prime (2 * 356 - 1)) (h2 : ¬ Nat.Prime (3 * 356 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 356 ∧ Nat.Prime (356 + a * (356 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_357 (he : Even 357) (h1 : ¬ Nat.Prime (2 * 357 - 1)) (h2 : ¬ Nat.Prime (3 * 357 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 357 ∧ Nat.Prime (357 + a * (357 - a)) :=
  absurd he (by decide)
private theorem exists_358 (he : Even 358) (h1 : ¬ Nat.Prime (2 * 358 - 1)) (h2 : ¬ Nat.Prime (3 * 358 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 358 ∧ Nat.Prime (358 + a * (358 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_359 (he : Even 359) (h1 : ¬ Nat.Prime (2 * 359 - 1)) (h2 : ¬ Nat.Prime (3 * 359 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 359 ∧ Nat.Prime (359 + a * (359 - a)) :=
  absurd he (by decide)
private theorem exists_360 (he : Even 360) (h1 : ¬ Nat.Prime (2 * 360 - 1)) (h2 : ¬ Nat.Prime (3 * 360 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 360 ∧ Nat.Prime (360 + a * (360 - a)) :=
  absurd (by norm_num) h1
private theorem exists_361 (he : Even 361) (h1 : ¬ Nat.Prime (2 * 361 - 1)) (h2 : ¬ Nat.Prime (3 * 361 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 361 ∧ Nat.Prime (361 + a * (361 - a)) :=
  absurd he (by decide)
private theorem exists_362 (he : Even 362) (h1 : ¬ Nat.Prime (2 * 362 - 1)) (h2 : ¬ Nat.Prime (3 * 362 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 362 ∧ Nat.Prime (362 + a * (362 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_363 (he : Even 363) (h1 : ¬ Nat.Prime (2 * 363 - 1)) (h2 : ¬ Nat.Prime (3 * 363 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 363 ∧ Nat.Prime (363 + a * (363 - a)) :=
  absurd he (by decide)
private theorem exists_364 (he : Even 364) (h1 : ¬ Nat.Prime (2 * 364 - 1)) (h2 : ¬ Nat.Prime (3 * 364 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 364 ∧ Nat.Prime (364 + a * (364 - a)) :=
  absurd (by norm_num) h1
private theorem exists_365 (he : Even 365) (h1 : ¬ Nat.Prime (2 * 365 - 1)) (h2 : ¬ Nat.Prime (3 * 365 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 365 ∧ Nat.Prime (365 + a * (365 - a)) :=
  absurd he (by decide)
private theorem exists_366 (he : Even 366) (h1 : ¬ Nat.Prime (2 * 366 - 1)) (h2 : ¬ Nat.Prime (3 * 366 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 366 ∧ Nat.Prime (366 + a * (366 - a)) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_367 (he : Even 367) (h1 : ¬ Nat.Prime (2 * 367 - 1)) (h2 : ¬ Nat.Prime (3 * 367 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 367 ∧ Nat.Prime (367 + a * (367 - a)) :=
  absurd he (by decide)
private theorem exists_368 (he : Even 368) (h1 : ¬ Nat.Prime (2 * 368 - 1)) (h2 : ¬ Nat.Prime (3 * 368 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 368 ∧ Nat.Prime (368 + a * (368 - a)) :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_369 (he : Even 369) (h1 : ¬ Nat.Prime (2 * 369 - 1)) (h2 : ¬ Nat.Prime (3 * 369 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 369 ∧ Nat.Prime (369 + a * (369 - a)) :=
  absurd he (by decide)
private theorem exists_370 (he : Even 370) (h1 : ¬ Nat.Prime (2 * 370 - 1)) (h2 : ¬ Nat.Prime (3 * 370 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 370 ∧ Nat.Prime (370 + a * (370 - a)) :=
  absurd (by norm_num) h1
private theorem exists_371 (he : Even 371) (h1 : ¬ Nat.Prime (2 * 371 - 1)) (h2 : ¬ Nat.Prime (3 * 371 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 371 ∧ Nat.Prime (371 + a * (371 - a)) :=
  absurd he (by decide)
private theorem exists_372 (he : Even 372) (h1 : ¬ Nat.Prime (2 * 372 - 1)) (h2 : ¬ Nat.Prime (3 * 372 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 372 ∧ Nat.Prime (372 + a * (372 - a)) :=
  absurd (by norm_num) h1
private theorem exists_373 (he : Even 373) (h1 : ¬ Nat.Prime (2 * 373 - 1)) (h2 : ¬ Nat.Prime (3 * 373 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 373 ∧ Nat.Prime (373 + a * (373 - a)) :=
  absurd he (by decide)
private theorem exists_374 (he : Even 374) (h1 : ¬ Nat.Prime (2 * 374 - 1)) (h2 : ¬ Nat.Prime (3 * 374 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 374 ∧ Nat.Prime (374 + a * (374 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_375 (he : Even 375) (h1 : ¬ Nat.Prime (2 * 375 - 1)) (h2 : ¬ Nat.Prime (3 * 375 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 375 ∧ Nat.Prime (375 + a * (375 - a)) :=
  absurd he (by decide)
private theorem exists_376 (he : Even 376) (h1 : ¬ Nat.Prime (2 * 376 - 1)) (h2 : ¬ Nat.Prime (3 * 376 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 376 ∧ Nat.Prime (376 + a * (376 - a)) :=
  absurd (by norm_num) h1
private theorem exists_377 (he : Even 377) (h1 : ¬ Nat.Prime (2 * 377 - 1)) (h2 : ¬ Nat.Prime (3 * 377 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 377 ∧ Nat.Prime (377 + a * (377 - a)) :=
  absurd he (by decide)
private theorem exists_378 (he : Even 378) (h1 : ¬ Nat.Prime (2 * 378 - 1)) (h2 : ¬ Nat.Prime (3 * 378 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 378 ∧ Nat.Prime (378 + a * (378 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_379 (he : Even 379) (h1 : ¬ Nat.Prime (2 * 379 - 1)) (h2 : ¬ Nat.Prime (3 * 379 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 379 ∧ Nat.Prime (379 + a * (379 - a)) :=
  absurd he (by decide)
private theorem exists_380 (he : Even 380) (h1 : ¬ Nat.Prime (2 * 380 - 1)) (h2 : ¬ Nat.Prime (3 * 380 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 380 ∧ Nat.Prime (380 + a * (380 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_381 (he : Even 381) (h1 : ¬ Nat.Prime (2 * 381 - 1)) (h2 : ¬ Nat.Prime (3 * 381 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 381 ∧ Nat.Prime (381 + a * (381 - a)) :=
  absurd he (by decide)
private theorem exists_382 (he : Even 382) (h1 : ¬ Nat.Prime (2 * 382 - 1)) (h2 : ¬ Nat.Prime (3 * 382 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 382 ∧ Nat.Prime (382 + a * (382 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_383 (he : Even 383) (h1 : ¬ Nat.Prime (2 * 383 - 1)) (h2 : ¬ Nat.Prime (3 * 383 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 383 ∧ Nat.Prime (383 + a * (383 - a)) :=
  absurd he (by decide)
private theorem exists_384 (he : Even 384) (h1 : ¬ Nat.Prime (2 * 384 - 1)) (h2 : ¬ Nat.Prime (3 * 384 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 384 ∧ Nat.Prime (384 + a * (384 - a)) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_385 (he : Even 385) (h1 : ¬ Nat.Prime (2 * 385 - 1)) (h2 : ¬ Nat.Prime (3 * 385 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 385 ∧ Nat.Prime (385 + a * (385 - a)) :=
  absurd he (by decide)
private theorem exists_386 (he : Even 386) (h1 : ¬ Nat.Prime (2 * 386 - 1)) (h2 : ¬ Nat.Prime (3 * 386 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 386 ∧ Nat.Prime (386 + a * (386 - a)) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_387 (he : Even 387) (h1 : ¬ Nat.Prime (2 * 387 - 1)) (h2 : ¬ Nat.Prime (3 * 387 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 387 ∧ Nat.Prime (387 + a * (387 - a)) :=
  absurd he (by decide)
private theorem exists_388 (he : Even 388) (h1 : ¬ Nat.Prime (2 * 388 - 1)) (h2 : ¬ Nat.Prime (3 * 388 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 388 ∧ Nat.Prime (388 + a * (388 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_389 (he : Even 389) (h1 : ¬ Nat.Prime (2 * 389 - 1)) (h2 : ¬ Nat.Prime (3 * 389 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 389 ∧ Nat.Prime (389 + a * (389 - a)) :=
  absurd he (by decide)
private theorem exists_390 (he : Even 390) (h1 : ¬ Nat.Prime (2 * 390 - 1)) (h2 : ¬ Nat.Prime (3 * 390 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 390 ∧ Nat.Prime (390 + a * (390 - a)) :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_391 (he : Even 391) (h1 : ¬ Nat.Prime (2 * 391 - 1)) (h2 : ¬ Nat.Prime (3 * 391 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 391 ∧ Nat.Prime (391 + a * (391 - a)) :=
  absurd he (by decide)
private theorem exists_392 (he : Even 392) (h1 : ¬ Nat.Prime (2 * 392 - 1)) (h2 : ¬ Nat.Prime (3 * 392 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 392 ∧ Nat.Prime (392 + a * (392 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_393 (he : Even 393) (h1 : ¬ Nat.Prime (2 * 393 - 1)) (h2 : ¬ Nat.Prime (3 * 393 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 393 ∧ Nat.Prime (393 + a * (393 - a)) :=
  absurd he (by decide)
private theorem exists_394 (he : Even 394) (h1 : ¬ Nat.Prime (2 * 394 - 1)) (h2 : ¬ Nat.Prime (3 * 394 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 394 ∧ Nat.Prime (394 + a * (394 - a)) :=
  absurd (by norm_num) h1
private theorem exists_395 (he : Even 395) (h1 : ¬ Nat.Prime (2 * 395 - 1)) (h2 : ¬ Nat.Prime (3 * 395 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 395 ∧ Nat.Prime (395 + a * (395 - a)) :=
  absurd he (by decide)
private theorem exists_396 (he : Even 396) (h1 : ¬ Nat.Prime (2 * 396 - 1)) (h2 : ¬ Nat.Prime (3 * 396 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 396 ∧ Nat.Prime (396 + a * (396 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_397 (he : Even 397) (h1 : ¬ Nat.Prime (2 * 397 - 1)) (h2 : ¬ Nat.Prime (3 * 397 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 397 ∧ Nat.Prime (397 + a * (397 - a)) :=
  absurd he (by decide)
private theorem exists_398 (he : Even 398) (h1 : ¬ Nat.Prime (2 * 398 - 1)) (h2 : ¬ Nat.Prime (3 * 398 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 398 ∧ Nat.Prime (398 + a * (398 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_399 (he : Even 399) (h1 : ¬ Nat.Prime (2 * 399 - 1)) (h2 : ¬ Nat.Prime (3 * 399 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 399 ∧ Nat.Prime (399 + a * (399 - a)) :=
  absurd he (by decide)
private theorem exists_400 (he : Even 400) (h1 : ¬ Nat.Prime (2 * 400 - 1)) (h2 : ¬ Nat.Prime (3 * 400 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 400 ∧ Nat.Prime (400 + a * (400 - a)) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_401 (he : Even 401) (h1 : ¬ Nat.Prime (2 * 401 - 1)) (h2 : ¬ Nat.Prime (3 * 401 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 401 ∧ Nat.Prime (401 + a * (401 - a)) :=
  absurd he (by decide)
private theorem exists_402 (he : Even 402) (h1 : ¬ Nat.Prime (2 * 402 - 1)) (h2 : ¬ Nat.Prime (3 * 402 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 402 ∧ Nat.Prime (402 + a * (402 - a)) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_403 (he : Even 403) (h1 : ¬ Nat.Prime (2 * 403 - 1)) (h2 : ¬ Nat.Prime (3 * 403 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 403 ∧ Nat.Prime (403 + a * (403 - a)) :=
  absurd he (by decide)
private theorem exists_404 (he : Even 404) (h1 : ¬ Nat.Prime (2 * 404 - 1)) (h2 : ¬ Nat.Prime (3 * 404 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 404 ∧ Nat.Prime (404 + a * (404 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_405 (he : Even 405) (h1 : ¬ Nat.Prime (2 * 405 - 1)) (h2 : ¬ Nat.Prime (3 * 405 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 405 ∧ Nat.Prime (405 + a * (405 - a)) :=
  absurd he (by decide)
private theorem exists_406 (he : Even 406) (h1 : ¬ Nat.Prime (2 * 406 - 1)) (h2 : ¬ Nat.Prime (3 * 406 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 406 ∧ Nat.Prime (406 + a * (406 - a)) :=
  absurd (by norm_num) h1
private theorem exists_407 (he : Even 407) (h1 : ¬ Nat.Prime (2 * 407 - 1)) (h2 : ¬ Nat.Prime (3 * 407 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 407 ∧ Nat.Prime (407 + a * (407 - a)) :=
  absurd he (by decide)
private theorem exists_408 (he : Even 408) (h1 : ¬ Nat.Prime (2 * 408 - 1)) (h2 : ¬ Nat.Prime (3 * 408 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 408 ∧ Nat.Prime (408 + a * (408 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_409 (he : Even 409) (h1 : ¬ Nat.Prime (2 * 409 - 1)) (h2 : ¬ Nat.Prime (3 * 409 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 409 ∧ Nat.Prime (409 + a * (409 - a)) :=
  absurd he (by decide)
private theorem exists_410 (he : Even 410) (h1 : ¬ Nat.Prime (2 * 410 - 1)) (h2 : ¬ Nat.Prime (3 * 410 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 410 ∧ Nat.Prime (410 + a * (410 - a)) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_411 (he : Even 411) (h1 : ¬ Nat.Prime (2 * 411 - 1)) (h2 : ¬ Nat.Prime (3 * 411 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 411 ∧ Nat.Prime (411 + a * (411 - a)) :=
  absurd he (by decide)
private theorem exists_412 (he : Even 412) (h1 : ¬ Nat.Prime (2 * 412 - 1)) (h2 : ¬ Nat.Prime (3 * 412 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 412 ∧ Nat.Prime (412 + a * (412 - a)) :=
  absurd (by norm_num) h1
private theorem exists_413 (he : Even 413) (h1 : ¬ Nat.Prime (2 * 413 - 1)) (h2 : ¬ Nat.Prime (3 * 413 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 413 ∧ Nat.Prime (413 + a * (413 - a)) :=
  absurd he (by decide)
private theorem exists_414 (he : Even 414) (h1 : ¬ Nat.Prime (2 * 414 - 1)) (h2 : ¬ Nat.Prime (3 * 414 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 414 ∧ Nat.Prime (414 + a * (414 - a)) :=
  absurd (by norm_num) h1
private theorem exists_415 (he : Even 415) (h1 : ¬ Nat.Prime (2 * 415 - 1)) (h2 : ¬ Nat.Prime (3 * 415 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 415 ∧ Nat.Prime (415 + a * (415 - a)) :=
  absurd he (by decide)
private theorem exists_416 (he : Even 416) (h1 : ¬ Nat.Prime (2 * 416 - 1)) (h2 : ¬ Nat.Prime (3 * 416 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 416 ∧ Nat.Prime (416 + a * (416 - a)) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_417 (he : Even 417) (h1 : ¬ Nat.Prime (2 * 417 - 1)) (h2 : ¬ Nat.Prime (3 * 417 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 417 ∧ Nat.Prime (417 + a * (417 - a)) :=
  absurd he (by decide)
private theorem exists_418 (he : Even 418) (h1 : ¬ Nat.Prime (2 * 418 - 1)) (h2 : ¬ Nat.Prime (3 * 418 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 418 ∧ Nat.Prime (418 + a * (418 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_419 (he : Even 419) (h1 : ¬ Nat.Prime (2 * 419 - 1)) (h2 : ¬ Nat.Prime (3 * 419 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 419 ∧ Nat.Prime (419 + a * (419 - a)) :=
  absurd he (by decide)
private theorem exists_420 (he : Even 420) (h1 : ¬ Nat.Prime (2 * 420 - 1)) (h2 : ¬ Nat.Prime (3 * 420 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 420 ∧ Nat.Prime (420 + a * (420 - a)) :=
  absurd (by norm_num) h1
private theorem exists_421 (he : Even 421) (h1 : ¬ Nat.Prime (2 * 421 - 1)) (h2 : ¬ Nat.Prime (3 * 421 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 421 ∧ Nat.Prime (421 + a * (421 - a)) :=
  absurd he (by decide)
private theorem exists_422 (he : Even 422) (h1 : ¬ Nat.Prime (2 * 422 - 1)) (h2 : ¬ Nat.Prime (3 * 422 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 422 ∧ Nat.Prime (422 + a * (422 - a)) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_423 (he : Even 423) (h1 : ¬ Nat.Prime (2 * 423 - 1)) (h2 : ¬ Nat.Prime (3 * 423 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 423 ∧ Nat.Prime (423 + a * (423 - a)) :=
  absurd he (by decide)
private theorem exists_424 (he : Even 424) (h1 : ¬ Nat.Prime (2 * 424 - 1)) (h2 : ¬ Nat.Prime (3 * 424 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 424 ∧ Nat.Prime (424 + a * (424 - a)) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_425 (he : Even 425) (h1 : ¬ Nat.Prime (2 * 425 - 1)) (h2 : ¬ Nat.Prime (3 * 425 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 425 ∧ Nat.Prime (425 + a * (425 - a)) :=
  absurd he (by decide)
private theorem exists_426 (he : Even 426) (h1 : ¬ Nat.Prime (2 * 426 - 1)) (h2 : ¬ Nat.Prime (3 * 426 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 426 ∧ Nat.Prime (426 + a * (426 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_427 (he : Even 427) (h1 : ¬ Nat.Prime (2 * 427 - 1)) (h2 : ¬ Nat.Prime (3 * 427 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 427 ∧ Nat.Prime (427 + a * (427 - a)) :=
  absurd he (by decide)
private theorem exists_428 (he : Even 428) (h1 : ¬ Nat.Prime (2 * 428 - 1)) (h2 : ¬ Nat.Prime (3 * 428 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 428 ∧ Nat.Prime (428 + a * (428 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_429 (he : Even 429) (h1 : ¬ Nat.Prime (2 * 429 - 1)) (h2 : ¬ Nat.Prime (3 * 429 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 429 ∧ Nat.Prime (429 + a * (429 - a)) :=
  absurd he (by decide)
private theorem exists_430 (he : Even 430) (h1 : ¬ Nat.Prime (2 * 430 - 1)) (h2 : ¬ Nat.Prime (3 * 430 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 430 ∧ Nat.Prime (430 + a * (430 - a)) :=
  absurd (by norm_num) h1
private theorem exists_431 (he : Even 431) (h1 : ¬ Nat.Prime (2 * 431 - 1)) (h2 : ¬ Nat.Prime (3 * 431 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 431 ∧ Nat.Prime (431 + a * (431 - a)) :=
  absurd he (by decide)
private theorem exists_432 (he : Even 432) (h1 : ¬ Nat.Prime (2 * 432 - 1)) (h2 : ¬ Nat.Prime (3 * 432 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 432 ∧ Nat.Prime (432 + a * (432 - a)) :=
  absurd (by norm_num) h1
private theorem exists_433 (he : Even 433) (h1 : ¬ Nat.Prime (2 * 433 - 1)) (h2 : ¬ Nat.Prime (3 * 433 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 433 ∧ Nat.Prime (433 + a * (433 - a)) :=
  absurd he (by decide)
private theorem exists_434 (he : Even 434) (h1 : ¬ Nat.Prime (2 * 434 - 1)) (h2 : ¬ Nat.Prime (3 * 434 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 434 ∧ Nat.Prime (434 + a * (434 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_435 (he : Even 435) (h1 : ¬ Nat.Prime (2 * 435 - 1)) (h2 : ¬ Nat.Prime (3 * 435 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 435 ∧ Nat.Prime (435 + a * (435 - a)) :=
  absurd he (by decide)
private theorem exists_436 (he : Even 436) (h1 : ¬ Nat.Prime (2 * 436 - 1)) (h2 : ¬ Nat.Prime (3 * 436 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 436 ∧ Nat.Prime (436 + a * (436 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_437 (he : Even 437) (h1 : ¬ Nat.Prime (2 * 437 - 1)) (h2 : ¬ Nat.Prime (3 * 437 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 437 ∧ Nat.Prime (437 + a * (437 - a)) :=
  absurd he (by decide)
private theorem exists_438 (he : Even 438) (h1 : ¬ Nat.Prime (2 * 438 - 1)) (h2 : ¬ Nat.Prime (3 * 438 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 438 ∧ Nat.Prime (438 + a * (438 - a)) :=
  ⟨35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_439 (he : Even 439) (h1 : ¬ Nat.Prime (2 * 439 - 1)) (h2 : ¬ Nat.Prime (3 * 439 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 439 ∧ Nat.Prime (439 + a * (439 - a)) :=
  absurd he (by decide)
private theorem exists_440 (he : Even 440) (h1 : ¬ Nat.Prime (2 * 440 - 1)) (h2 : ¬ Nat.Prime (3 * 440 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 440 ∧ Nat.Prime (440 + a * (440 - a)) :=
  ⟨21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_441 (he : Even 441) (h1 : ¬ Nat.Prime (2 * 441 - 1)) (h2 : ¬ Nat.Prime (3 * 441 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 441 ∧ Nat.Prime (441 + a * (441 - a)) :=
  absurd he (by decide)
private theorem exists_442 (he : Even 442) (h1 : ¬ Nat.Prime (2 * 442 - 1)) (h2 : ¬ Nat.Prime (3 * 442 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 442 ∧ Nat.Prime (442 + a * (442 - a)) :=
  absurd (by norm_num) h1
private theorem exists_443 (he : Even 443) (h1 : ¬ Nat.Prime (2 * 443 - 1)) (h2 : ¬ Nat.Prime (3 * 443 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 443 ∧ Nat.Prime (443 + a * (443 - a)) :=
  absurd he (by decide)
private theorem exists_444 (he : Even 444) (h1 : ¬ Nat.Prime (2 * 444 - 1)) (h2 : ¬ Nat.Prime (3 * 444 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 444 ∧ Nat.Prime (444 + a * (444 - a)) :=
  absurd (by norm_num) h1
private theorem exists_445 (he : Even 445) (h1 : ¬ Nat.Prime (2 * 445 - 1)) (h2 : ¬ Nat.Prime (3 * 445 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 445 ∧ Nat.Prime (445 + a * (445 - a)) :=
  absurd he (by decide)
private theorem exists_446 (he : Even 446) (h1 : ¬ Nat.Prime (2 * 446 - 1)) (h2 : ¬ Nat.Prime (3 * 446 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 446 ∧ Nat.Prime (446 + a * (446 - a)) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_447 (he : Even 447) (h1 : ¬ Nat.Prime (2 * 447 - 1)) (h2 : ¬ Nat.Prime (3 * 447 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 447 ∧ Nat.Prime (447 + a * (447 - a)) :=
  absurd he (by decide)
private theorem exists_448 (he : Even 448) (h1 : ¬ Nat.Prime (2 * 448 - 1)) (h2 : ¬ Nat.Prime (3 * 448 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 448 ∧ Nat.Prime (448 + a * (448 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_449 (he : Even 449) (h1 : ¬ Nat.Prime (2 * 449 - 1)) (h2 : ¬ Nat.Prime (3 * 449 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 449 ∧ Nat.Prime (449 + a * (449 - a)) :=
  absurd he (by decide)
private theorem exists_450 (he : Even 450) (h1 : ¬ Nat.Prime (2 * 450 - 1)) (h2 : ¬ Nat.Prime (3 * 450 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 450 ∧ Nat.Prime (450 + a * (450 - a)) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_451 (he : Even 451) (h1 : ¬ Nat.Prime (2 * 451 - 1)) (h2 : ¬ Nat.Prime (3 * 451 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 451 ∧ Nat.Prime (451 + a * (451 - a)) :=
  absurd he (by decide)
private theorem exists_452 (he : Even 452) (h1 : ¬ Nat.Prime (2 * 452 - 1)) (h2 : ¬ Nat.Prime (3 * 452 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 452 ∧ Nat.Prime (452 + a * (452 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_453 (he : Even 453) (h1 : ¬ Nat.Prime (2 * 453 - 1)) (h2 : ¬ Nat.Prime (3 * 453 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 453 ∧ Nat.Prime (453 + a * (453 - a)) :=
  absurd he (by decide)
private theorem exists_454 (he : Even 454) (h1 : ¬ Nat.Prime (2 * 454 - 1)) (h2 : ¬ Nat.Prime (3 * 454 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 454 ∧ Nat.Prime (454 + a * (454 - a)) :=
  absurd (by norm_num) h1
private theorem exists_455 (he : Even 455) (h1 : ¬ Nat.Prime (2 * 455 - 1)) (h2 : ¬ Nat.Prime (3 * 455 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 455 ∧ Nat.Prime (455 + a * (455 - a)) :=
  absurd he (by decide)
private theorem exists_456 (he : Even 456) (h1 : ¬ Nat.Prime (2 * 456 - 1)) (h2 : ¬ Nat.Prime (3 * 456 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 456 ∧ Nat.Prime (456 + a * (456 - a)) :=
  absurd (by norm_num) h1
private theorem exists_457 (he : Even 457) (h1 : ¬ Nat.Prime (2 * 457 - 1)) (h2 : ¬ Nat.Prime (3 * 457 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 457 ∧ Nat.Prime (457 + a * (457 - a)) :=
  absurd he (by decide)
private theorem exists_458 (he : Even 458) (h1 : ¬ Nat.Prime (2 * 458 - 1)) (h2 : ¬ Nat.Prime (3 * 458 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 458 ∧ Nat.Prime (458 + a * (458 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_459 (he : Even 459) (h1 : ¬ Nat.Prime (2 * 459 - 1)) (h2 : ¬ Nat.Prime (3 * 459 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 459 ∧ Nat.Prime (459 + a * (459 - a)) :=
  absurd he (by decide)
private theorem exists_460 (he : Even 460) (h1 : ¬ Nat.Prime (2 * 460 - 1)) (h2 : ¬ Nat.Prime (3 * 460 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 460 ∧ Nat.Prime (460 + a * (460 - a)) :=
  absurd (by norm_num) h1
private theorem exists_461 (he : Even 461) (h1 : ¬ Nat.Prime (2 * 461 - 1)) (h2 : ¬ Nat.Prime (3 * 461 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 461 ∧ Nat.Prime (461 + a * (461 - a)) :=
  absurd he (by decide)
private theorem exists_462 (he : Even 462) (h1 : ¬ Nat.Prime (2 * 462 - 1)) (h2 : ¬ Nat.Prime (3 * 462 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 462 ∧ Nat.Prime (462 + a * (462 - a)) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_463 (he : Even 463) (h1 : ¬ Nat.Prime (2 * 463 - 1)) (h2 : ¬ Nat.Prime (3 * 463 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 463 ∧ Nat.Prime (463 + a * (463 - a)) :=
  absurd he (by decide)
private theorem exists_464 (he : Even 464) (h1 : ¬ Nat.Prime (2 * 464 - 1)) (h2 : ¬ Nat.Prime (3 * 464 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 464 ∧ Nat.Prime (464 + a * (464 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_465 (he : Even 465) (h1 : ¬ Nat.Prime (2 * 465 - 1)) (h2 : ¬ Nat.Prime (3 * 465 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 465 ∧ Nat.Prime (465 + a * (465 - a)) :=
  absurd he (by decide)
private theorem exists_466 (he : Even 466) (h1 : ¬ Nat.Prime (2 * 466 - 1)) (h2 : ¬ Nat.Prime (3 * 466 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 466 ∧ Nat.Prime (466 + a * (466 - a)) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_467 (he : Even 467) (h1 : ¬ Nat.Prime (2 * 467 - 1)) (h2 : ¬ Nat.Prime (3 * 467 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 467 ∧ Nat.Prime (467 + a * (467 - a)) :=
  absurd he (by decide)
private theorem exists_468 (he : Even 468) (h1 : ¬ Nat.Prime (2 * 468 - 1)) (h2 : ¬ Nat.Prime (3 * 468 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 468 ∧ Nat.Prime (468 + a * (468 - a)) :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_469 (he : Even 469) (h1 : ¬ Nat.Prime (2 * 469 - 1)) (h2 : ¬ Nat.Prime (3 * 469 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 469 ∧ Nat.Prime (469 + a * (469 - a)) :=
  absurd he (by decide)
private theorem exists_470 (he : Even 470) (h1 : ¬ Nat.Prime (2 * 470 - 1)) (h2 : ¬ Nat.Prime (3 * 470 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 470 ∧ Nat.Prime (470 + a * (470 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_471 (he : Even 471) (h1 : ¬ Nat.Prime (2 * 471 - 1)) (h2 : ¬ Nat.Prime (3 * 471 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 471 ∧ Nat.Prime (471 + a * (471 - a)) :=
  absurd he (by decide)
private theorem exists_472 (he : Even 472) (h1 : ¬ Nat.Prime (2 * 472 - 1)) (h2 : ¬ Nat.Prime (3 * 472 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 472 ∧ Nat.Prime (472 + a * (472 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_473 (he : Even 473) (h1 : ¬ Nat.Prime (2 * 473 - 1)) (h2 : ¬ Nat.Prime (3 * 473 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 473 ∧ Nat.Prime (473 + a * (473 - a)) :=
  absurd he (by decide)
private theorem exists_474 (he : Even 474) (h1 : ¬ Nat.Prime (2 * 474 - 1)) (h2 : ¬ Nat.Prime (3 * 474 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 474 ∧ Nat.Prime (474 + a * (474 - a)) :=
  absurd (by norm_num) h1
private theorem exists_475 (he : Even 475) (h1 : ¬ Nat.Prime (2 * 475 - 1)) (h2 : ¬ Nat.Prime (3 * 475 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 475 ∧ Nat.Prime (475 + a * (475 - a)) :=
  absurd he (by decide)
private theorem exists_476 (he : Even 476) (h1 : ¬ Nat.Prime (2 * 476 - 1)) (h2 : ¬ Nat.Prime (3 * 476 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 476 ∧ Nat.Prime (476 + a * (476 - a)) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_477 (he : Even 477) (h1 : ¬ Nat.Prime (2 * 477 - 1)) (h2 : ¬ Nat.Prime (3 * 477 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 477 ∧ Nat.Prime (477 + a * (477 - a)) :=
  absurd he (by decide)
private theorem exists_478 (he : Even 478) (h1 : ¬ Nat.Prime (2 * 478 - 1)) (h2 : ¬ Nat.Prime (3 * 478 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 478 ∧ Nat.Prime (478 + a * (478 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_479 (he : Even 479) (h1 : ¬ Nat.Prime (2 * 479 - 1)) (h2 : ¬ Nat.Prime (3 * 479 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 479 ∧ Nat.Prime (479 + a * (479 - a)) :=
  absurd he (by decide)
private theorem exists_480 (he : Even 480) (h1 : ¬ Nat.Prime (2 * 480 - 1)) (h2 : ¬ Nat.Prime (3 * 480 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 480 ∧ Nat.Prime (480 + a * (480 - a)) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_481 (he : Even 481) (h1 : ¬ Nat.Prime (2 * 481 - 1)) (h2 : ¬ Nat.Prime (3 * 481 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 481 ∧ Nat.Prime (481 + a * (481 - a)) :=
  absurd he (by decide)
private theorem exists_482 (he : Even 482) (h1 : ¬ Nat.Prime (2 * 482 - 1)) (h2 : ¬ Nat.Prime (3 * 482 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 482 ∧ Nat.Prime (482 + a * (482 - a)) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_483 (he : Even 483) (h1 : ¬ Nat.Prime (2 * 483 - 1)) (h2 : ¬ Nat.Prime (3 * 483 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 483 ∧ Nat.Prime (483 + a * (483 - a)) :=
  absurd he (by decide)
private theorem exists_484 (he : Even 484) (h1 : ¬ Nat.Prime (2 * 484 - 1)) (h2 : ¬ Nat.Prime (3 * 484 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 484 ∧ Nat.Prime (484 + a * (484 - a)) :=
  absurd (by norm_num) h1
private theorem exists_485 (he : Even 485) (h1 : ¬ Nat.Prime (2 * 485 - 1)) (h2 : ¬ Nat.Prime (3 * 485 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 485 ∧ Nat.Prime (485 + a * (485 - a)) :=
  absurd he (by decide)
private theorem exists_486 (he : Even 486) (h1 : ¬ Nat.Prime (2 * 486 - 1)) (h2 : ¬ Nat.Prime (3 * 486 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 486 ∧ Nat.Prime (486 + a * (486 - a)) :=
  absurd (by norm_num) h1
private theorem exists_487 (he : Even 487) (h1 : ¬ Nat.Prime (2 * 487 - 1)) (h2 : ¬ Nat.Prime (3 * 487 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 487 ∧ Nat.Prime (487 + a * (487 - a)) :=
  absurd he (by decide)
private theorem exists_488 (he : Even 488) (h1 : ¬ Nat.Prime (2 * 488 - 1)) (h2 : ¬ Nat.Prime (3 * 488 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 488 ∧ Nat.Prime (488 + a * (488 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_489 (he : Even 489) (h1 : ¬ Nat.Prime (2 * 489 - 1)) (h2 : ¬ Nat.Prime (3 * 489 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 489 ∧ Nat.Prime (489 + a * (489 - a)) :=
  absurd he (by decide)
private theorem exists_490 (he : Even 490) (h1 : ¬ Nat.Prime (2 * 490 - 1)) (h2 : ¬ Nat.Prime (3 * 490 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 490 ∧ Nat.Prime (490 + a * (490 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_491 (he : Even 491) (h1 : ¬ Nat.Prime (2 * 491 - 1)) (h2 : ¬ Nat.Prime (3 * 491 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 491 ∧ Nat.Prime (491 + a * (491 - a)) :=
  absurd he (by decide)
private theorem exists_492 (he : Even 492) (h1 : ¬ Nat.Prime (2 * 492 - 1)) (h2 : ¬ Nat.Prime (3 * 492 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 492 ∧ Nat.Prime (492 + a * (492 - a)) :=
  absurd (by norm_num) h1
private theorem exists_493 (he : Even 493) (h1 : ¬ Nat.Prime (2 * 493 - 1)) (h2 : ¬ Nat.Prime (3 * 493 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 493 ∧ Nat.Prime (493 + a * (493 - a)) :=
  absurd he (by decide)
private theorem exists_494 (he : Even 494) (h1 : ¬ Nat.Prime (2 * 494 - 1)) (h2 : ¬ Nat.Prime (3 * 494 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 494 ∧ Nat.Prime (494 + a * (494 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_495 (he : Even 495) (h1 : ¬ Nat.Prime (2 * 495 - 1)) (h2 : ¬ Nat.Prime (3 * 495 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 495 ∧ Nat.Prime (495 + a * (495 - a)) :=
  absurd he (by decide)
private theorem exists_496 (he : Even 496) (h1 : ¬ Nat.Prime (2 * 496 - 1)) (h2 : ¬ Nat.Prime (3 * 496 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 496 ∧ Nat.Prime (496 + a * (496 - a)) :=
  absurd (by norm_num) h1
private theorem exists_497 (he : Even 497) (h1 : ¬ Nat.Prime (2 * 497 - 1)) (h2 : ¬ Nat.Prime (3 * 497 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 497 ∧ Nat.Prime (497 + a * (497 - a)) :=
  absurd he (by decide)
private theorem exists_498 (he : Even 498) (h1 : ¬ Nat.Prime (2 * 498 - 1)) (h2 : ¬ Nat.Prime (3 * 498 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 498 ∧ Nat.Prime (498 + a * (498 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_499 (he : Even 499) (h1 : ¬ Nat.Prime (2 * 499 - 1)) (h2 : ¬ Nat.Prime (3 * 499 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 499 ∧ Nat.Prime (499 + a * (499 - a)) :=
  absurd he (by decide)
private theorem exists_500 (he : Even 500) (h1 : ¬ Nat.Prime (2 * 500 - 1)) (h2 : ¬ Nat.Prime (3 * 500 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 500 ∧ Nat.Prime (500 + a * (500 - a)) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_202_221 (n : ℕ) (hlo : 202 ≤ n) (hhi : n ≤ 221) (he : Even n) (h1 : ¬ Nat.Prime (2 * n - 1)) (h2 : ¬ Nat.Prime (3 * n - 4)) :
    ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a)) := by
  interval_cases n
  · exact exists_202 he h1 h2
  · exact exists_203 he h1 h2
  · exact exists_204 he h1 h2
  · exact exists_205 he h1 h2
  · exact exists_206 he h1 h2
  · exact exists_207 he h1 h2
  · exact exists_208 he h1 h2
  · exact exists_209 he h1 h2
  · exact exists_210 he h1 h2
  · exact exists_211 he h1 h2
  · exact exists_212 he h1 h2
  · exact exists_213 he h1 h2
  · exact exists_214 he h1 h2
  · exact exists_215 he h1 h2
  · exact exists_216 he h1 h2
  · exact exists_217 he h1 h2
  · exact exists_218 he h1 h2
  · exact exists_219 he h1 h2
  · exact exists_220 he h1 h2
  · exact exists_221 he h1 h2
private theorem exists_block_222_241 (n : ℕ) (hlo : 222 ≤ n) (hhi : n ≤ 241) (he : Even n) (h1 : ¬ Nat.Prime (2 * n - 1)) (h2 : ¬ Nat.Prime (3 * n - 4)) :
    ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a)) := by
  interval_cases n
  · exact exists_222 he h1 h2
  · exact exists_223 he h1 h2
  · exact exists_224 he h1 h2
  · exact exists_225 he h1 h2
  · exact exists_226 he h1 h2
  · exact exists_227 he h1 h2
  · exact exists_228 he h1 h2
  · exact exists_229 he h1 h2
  · exact exists_230 he h1 h2
  · exact exists_231 he h1 h2
  · exact exists_232 he h1 h2
  · exact exists_233 he h1 h2
  · exact exists_234 he h1 h2
  · exact exists_235 he h1 h2
  · exact exists_236 he h1 h2
  · exact exists_237 he h1 h2
  · exact exists_238 he h1 h2
  · exact exists_239 he h1 h2
  · exact exists_240 he h1 h2
  · exact exists_241 he h1 h2
private theorem exists_block_242_261 (n : ℕ) (hlo : 242 ≤ n) (hhi : n ≤ 261) (he : Even n) (h1 : ¬ Nat.Prime (2 * n - 1)) (h2 : ¬ Nat.Prime (3 * n - 4)) :
    ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a)) := by
  interval_cases n
  · exact exists_242 he h1 h2
  · exact exists_243 he h1 h2
  · exact exists_244 he h1 h2
  · exact exists_245 he h1 h2
  · exact exists_246 he h1 h2
  · exact exists_247 he h1 h2
  · exact exists_248 he h1 h2
  · exact exists_249 he h1 h2
  · exact exists_250 he h1 h2
  · exact exists_251 he h1 h2
  · exact exists_252 he h1 h2
  · exact exists_253 he h1 h2
  · exact exists_254 he h1 h2
  · exact exists_255 he h1 h2
  · exact exists_256 he h1 h2
  · exact exists_257 he h1 h2
  · exact exists_258 he h1 h2
  · exact exists_259 he h1 h2
  · exact exists_260 he h1 h2
  · exact exists_261 he h1 h2
private theorem exists_block_262_281 (n : ℕ) (hlo : 262 ≤ n) (hhi : n ≤ 281) (he : Even n) (h1 : ¬ Nat.Prime (2 * n - 1)) (h2 : ¬ Nat.Prime (3 * n - 4)) :
    ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a)) := by
  interval_cases n
  · exact exists_262 he h1 h2
  · exact exists_263 he h1 h2
  · exact exists_264 he h1 h2
  · exact exists_265 he h1 h2
  · exact exists_266 he h1 h2
  · exact exists_267 he h1 h2
  · exact exists_268 he h1 h2
  · exact exists_269 he h1 h2
  · exact exists_270 he h1 h2
  · exact exists_271 he h1 h2
  · exact exists_272 he h1 h2
  · exact exists_273 he h1 h2
  · exact exists_274 he h1 h2
  · exact exists_275 he h1 h2
  · exact exists_276 he h1 h2
  · exact exists_277 he h1 h2
  · exact exists_278 he h1 h2
  · exact exists_279 he h1 h2
  · exact exists_280 he h1 h2
  · exact exists_281 he h1 h2
private theorem exists_block_282_301 (n : ℕ) (hlo : 282 ≤ n) (hhi : n ≤ 301) (he : Even n) (h1 : ¬ Nat.Prime (2 * n - 1)) (h2 : ¬ Nat.Prime (3 * n - 4)) :
    ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a)) := by
  interval_cases n
  · exact exists_282 he h1 h2
  · exact exists_283 he h1 h2
  · exact exists_284 he h1 h2
  · exact exists_285 he h1 h2
  · exact exists_286 he h1 h2
  · exact exists_287 he h1 h2
  · exact exists_288 he h1 h2
  · exact exists_289 he h1 h2
  · exact exists_290 he h1 h2
  · exact exists_291 he h1 h2
  · exact exists_292 he h1 h2
  · exact exists_293 he h1 h2
  · exact exists_294 he h1 h2
  · exact exists_295 he h1 h2
  · exact exists_296 he h1 h2
  · exact exists_297 he h1 h2
  · exact exists_298 he h1 h2
  · exact exists_299 he h1 h2
  · exact exists_300 he h1 h2
  · exact exists_301 he h1 h2
private theorem exists_block_302_321 (n : ℕ) (hlo : 302 ≤ n) (hhi : n ≤ 321) (he : Even n) (h1 : ¬ Nat.Prime (2 * n - 1)) (h2 : ¬ Nat.Prime (3 * n - 4)) :
    ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a)) := by
  interval_cases n
  · exact exists_302 he h1 h2
  · exact exists_303 he h1 h2
  · exact exists_304 he h1 h2
  · exact exists_305 he h1 h2
  · exact exists_306 he h1 h2
  · exact exists_307 he h1 h2
  · exact exists_308 he h1 h2
  · exact exists_309 he h1 h2
  · exact exists_310 he h1 h2
  · exact exists_311 he h1 h2
  · exact exists_312 he h1 h2
  · exact exists_313 he h1 h2
  · exact exists_314 he h1 h2
  · exact exists_315 he h1 h2
  · exact exists_316 he h1 h2
  · exact exists_317 he h1 h2
  · exact exists_318 he h1 h2
  · exact exists_319 he h1 h2
  · exact exists_320 he h1 h2
  · exact exists_321 he h1 h2
private theorem exists_block_322_341 (n : ℕ) (hlo : 322 ≤ n) (hhi : n ≤ 341) (he : Even n) (h1 : ¬ Nat.Prime (2 * n - 1)) (h2 : ¬ Nat.Prime (3 * n - 4)) :
    ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a)) := by
  interval_cases n
  · exact exists_322 he h1 h2
  · exact exists_323 he h1 h2
  · exact exists_324 he h1 h2
  · exact exists_325 he h1 h2
  · exact exists_326 he h1 h2
  · exact exists_327 he h1 h2
  · exact exists_328 he h1 h2
  · exact exists_329 he h1 h2
  · exact exists_330 he h1 h2
  · exact exists_331 he h1 h2
  · exact exists_332 he h1 h2
  · exact exists_333 he h1 h2
  · exact exists_334 he h1 h2
  · exact exists_335 he h1 h2
  · exact exists_336 he h1 h2
  · exact exists_337 he h1 h2
  · exact exists_338 he h1 h2
  · exact exists_339 he h1 h2
  · exact exists_340 he h1 h2
  · exact exists_341 he h1 h2
private theorem exists_block_342_361 (n : ℕ) (hlo : 342 ≤ n) (hhi : n ≤ 361) (he : Even n) (h1 : ¬ Nat.Prime (2 * n - 1)) (h2 : ¬ Nat.Prime (3 * n - 4)) :
    ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a)) := by
  interval_cases n
  · exact exists_342 he h1 h2
  · exact exists_343 he h1 h2
  · exact exists_344 he h1 h2
  · exact exists_345 he h1 h2
  · exact exists_346 he h1 h2
  · exact exists_347 he h1 h2
  · exact exists_348 he h1 h2
  · exact exists_349 he h1 h2
  · exact exists_350 he h1 h2
  · exact exists_351 he h1 h2
  · exact exists_352 he h1 h2
  · exact exists_353 he h1 h2
  · exact exists_354 he h1 h2
  · exact exists_355 he h1 h2
  · exact exists_356 he h1 h2
  · exact exists_357 he h1 h2
  · exact exists_358 he h1 h2
  · exact exists_359 he h1 h2
  · exact exists_360 he h1 h2
  · exact exists_361 he h1 h2
private theorem exists_block_362_381 (n : ℕ) (hlo : 362 ≤ n) (hhi : n ≤ 381) (he : Even n) (h1 : ¬ Nat.Prime (2 * n - 1)) (h2 : ¬ Nat.Prime (3 * n - 4)) :
    ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a)) := by
  interval_cases n
  · exact exists_362 he h1 h2
  · exact exists_363 he h1 h2
  · exact exists_364 he h1 h2
  · exact exists_365 he h1 h2
  · exact exists_366 he h1 h2
  · exact exists_367 he h1 h2
  · exact exists_368 he h1 h2
  · exact exists_369 he h1 h2
  · exact exists_370 he h1 h2
  · exact exists_371 he h1 h2
  · exact exists_372 he h1 h2
  · exact exists_373 he h1 h2
  · exact exists_374 he h1 h2
  · exact exists_375 he h1 h2
  · exact exists_376 he h1 h2
  · exact exists_377 he h1 h2
  · exact exists_378 he h1 h2
  · exact exists_379 he h1 h2
  · exact exists_380 he h1 h2
  · exact exists_381 he h1 h2
private theorem exists_block_382_401 (n : ℕ) (hlo : 382 ≤ n) (hhi : n ≤ 401) (he : Even n) (h1 : ¬ Nat.Prime (2 * n - 1)) (h2 : ¬ Nat.Prime (3 * n - 4)) :
    ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a)) := by
  interval_cases n
  · exact exists_382 he h1 h2
  · exact exists_383 he h1 h2
  · exact exists_384 he h1 h2
  · exact exists_385 he h1 h2
  · exact exists_386 he h1 h2
  · exact exists_387 he h1 h2
  · exact exists_388 he h1 h2
  · exact exists_389 he h1 h2
  · exact exists_390 he h1 h2
  · exact exists_391 he h1 h2
  · exact exists_392 he h1 h2
  · exact exists_393 he h1 h2
  · exact exists_394 he h1 h2
  · exact exists_395 he h1 h2
  · exact exists_396 he h1 h2
  · exact exists_397 he h1 h2
  · exact exists_398 he h1 h2
  · exact exists_399 he h1 h2
  · exact exists_400 he h1 h2
  · exact exists_401 he h1 h2
private theorem exists_block_402_421 (n : ℕ) (hlo : 402 ≤ n) (hhi : n ≤ 421) (he : Even n) (h1 : ¬ Nat.Prime (2 * n - 1)) (h2 : ¬ Nat.Prime (3 * n - 4)) :
    ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a)) := by
  interval_cases n
  · exact exists_402 he h1 h2
  · exact exists_403 he h1 h2
  · exact exists_404 he h1 h2
  · exact exists_405 he h1 h2
  · exact exists_406 he h1 h2
  · exact exists_407 he h1 h2
  · exact exists_408 he h1 h2
  · exact exists_409 he h1 h2
  · exact exists_410 he h1 h2
  · exact exists_411 he h1 h2
  · exact exists_412 he h1 h2
  · exact exists_413 he h1 h2
  · exact exists_414 he h1 h2
  · exact exists_415 he h1 h2
  · exact exists_416 he h1 h2
  · exact exists_417 he h1 h2
  · exact exists_418 he h1 h2
  · exact exists_419 he h1 h2
  · exact exists_420 he h1 h2
  · exact exists_421 he h1 h2
private theorem exists_block_422_441 (n : ℕ) (hlo : 422 ≤ n) (hhi : n ≤ 441) (he : Even n) (h1 : ¬ Nat.Prime (2 * n - 1)) (h2 : ¬ Nat.Prime (3 * n - 4)) :
    ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a)) := by
  interval_cases n
  · exact exists_422 he h1 h2
  · exact exists_423 he h1 h2
  · exact exists_424 he h1 h2
  · exact exists_425 he h1 h2
  · exact exists_426 he h1 h2
  · exact exists_427 he h1 h2
  · exact exists_428 he h1 h2
  · exact exists_429 he h1 h2
  · exact exists_430 he h1 h2
  · exact exists_431 he h1 h2
  · exact exists_432 he h1 h2
  · exact exists_433 he h1 h2
  · exact exists_434 he h1 h2
  · exact exists_435 he h1 h2
  · exact exists_436 he h1 h2
  · exact exists_437 he h1 h2
  · exact exists_438 he h1 h2
  · exact exists_439 he h1 h2
  · exact exists_440 he h1 h2
  · exact exists_441 he h1 h2
private theorem exists_block_442_461 (n : ℕ) (hlo : 442 ≤ n) (hhi : n ≤ 461) (he : Even n) (h1 : ¬ Nat.Prime (2 * n - 1)) (h2 : ¬ Nat.Prime (3 * n - 4)) :
    ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a)) := by
  interval_cases n
  · exact exists_442 he h1 h2
  · exact exists_443 he h1 h2
  · exact exists_444 he h1 h2
  · exact exists_445 he h1 h2
  · exact exists_446 he h1 h2
  · exact exists_447 he h1 h2
  · exact exists_448 he h1 h2
  · exact exists_449 he h1 h2
  · exact exists_450 he h1 h2
  · exact exists_451 he h1 h2
  · exact exists_452 he h1 h2
  · exact exists_453 he h1 h2
  · exact exists_454 he h1 h2
  · exact exists_455 he h1 h2
  · exact exists_456 he h1 h2
  · exact exists_457 he h1 h2
  · exact exists_458 he h1 h2
  · exact exists_459 he h1 h2
  · exact exists_460 he h1 h2
  · exact exists_461 he h1 h2
private theorem exists_block_462_481 (n : ℕ) (hlo : 462 ≤ n) (hhi : n ≤ 481) (he : Even n) (h1 : ¬ Nat.Prime (2 * n - 1)) (h2 : ¬ Nat.Prime (3 * n - 4)) :
    ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a)) := by
  interval_cases n
  · exact exists_462 he h1 h2
  · exact exists_463 he h1 h2
  · exact exists_464 he h1 h2
  · exact exists_465 he h1 h2
  · exact exists_466 he h1 h2
  · exact exists_467 he h1 h2
  · exact exists_468 he h1 h2
  · exact exists_469 he h1 h2
  · exact exists_470 he h1 h2
  · exact exists_471 he h1 h2
  · exact exists_472 he h1 h2
  · exact exists_473 he h1 h2
  · exact exists_474 he h1 h2
  · exact exists_475 he h1 h2
  · exact exists_476 he h1 h2
  · exact exists_477 he h1 h2
  · exact exists_478 he h1 h2
  · exact exists_479 he h1 h2
  · exact exists_480 he h1 h2
  · exact exists_481 he h1 h2
private theorem exists_block_482_500 (n : ℕ) (hlo : 482 ≤ n) (hhi : n ≤ 500) (he : Even n) (h1 : ¬ Nat.Prime (2 * n - 1)) (h2 : ¬ Nat.Prime (3 * n - 4)) :
    ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a)) := by
  interval_cases n
  · exact exists_482 he h1 h2
  · exact exists_483 he h1 h2
  · exact exists_484 he h1 h2
  · exact exists_485 he h1 h2
  · exact exists_486 he h1 h2
  · exact exists_487 he h1 h2
  · exact exists_488 he h1 h2
  · exact exists_489 he h1 h2
  · exact exists_490 he h1 h2
  · exact exists_491 he h1 h2
  · exact exists_492 he h1 h2
  · exact exists_493 he h1 h2
  · exact exists_494 he h1 h2
  · exact exists_495 he h1 h2
  · exact exists_496 he h1 h2
  · exact exists_497 he h1 h2
  · exact exists_498 he h1 h2
  · exact exists_499 he h1 h2
  · exact exists_500 he h1 h2

private theorem exists_of_range (n : ℕ) (hlo : 202 ≤ n) (hN : n ≤ 500) (he : Even n) (h1 : ¬ Nat.Prime (2 * n - 1)) (h2 : ¬ Nat.Prime (3 * n - 4)) :
    ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a)) := by
  rcases Nat.lt_or_ge n 222 with h222 | h222
  · exact exists_block_202_221 n hlo (Nat.lt_succ_iff.mp h222) he h1 h2
  rcases Nat.lt_or_ge n 242 with h242 | h242
  · exact exists_block_222_241 n h222 (Nat.lt_succ_iff.mp h242) he h1 h2
  rcases Nat.lt_or_ge n 262 with h262 | h262
  · exact exists_block_242_261 n h242 (Nat.lt_succ_iff.mp h262) he h1 h2
  rcases Nat.lt_or_ge n 282 with h282 | h282
  · exact exists_block_262_281 n h262 (Nat.lt_succ_iff.mp h282) he h1 h2
  rcases Nat.lt_or_ge n 302 with h302 | h302
  · exact exists_block_282_301 n h282 (Nat.lt_succ_iff.mp h302) he h1 h2
  rcases Nat.lt_or_ge n 322 with h322 | h322
  · exact exists_block_302_321 n h302 (Nat.lt_succ_iff.mp h322) he h1 h2
  rcases Nat.lt_or_ge n 342 with h342 | h342
  · exact exists_block_322_341 n h322 (Nat.lt_succ_iff.mp h342) he h1 h2
  rcases Nat.lt_or_ge n 362 with h362 | h362
  · exact exists_block_342_361 n h342 (Nat.lt_succ_iff.mp h362) he h1 h2
  rcases Nat.lt_or_ge n 382 with h382 | h382
  · exact exists_block_362_381 n h362 (Nat.lt_succ_iff.mp h382) he h1 h2
  rcases Nat.lt_or_ge n 402 with h402 | h402
  · exact exists_block_382_401 n h382 (Nat.lt_succ_iff.mp h402) he h1 h2
  rcases Nat.lt_or_ge n 422 with h422 | h422
  · exact exists_block_402_421 n h402 (Nat.lt_succ_iff.mp h422) he h1 h2
  rcases Nat.lt_or_ge n 442 with h442 | h442
  · exact exists_block_422_441 n h422 (Nat.lt_succ_iff.mp h442) he h1 h2
  rcases Nat.lt_or_ge n 462 with h462 | h462
  · exact exists_block_442_461 n h442 (Nat.lt_succ_iff.mp h462) he h1 h2
  rcases Nat.lt_or_ge n 482 with h482 | h482
  · exact exists_block_462_481 n h462 (Nat.lt_succ_iff.mp h482) he h1 h2
  exact exists_block_482_500 n h482 hN he h1 h2

def H1 : Prop :=
  ∀ n : ℕ, 200 < n → n ≤ 500 → Even n → ¬ Nat.Prime (2 * n - 1) → ¬ Nat.Prime (3 * n - 4) → ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a))

def H2 : Prop :=
  ∀ n : ℕ, 500 < n → Even n → ¬ Nat.Prime (2 * n - 1) → ¬ Nat.Prime (3 * n - 4) → ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a))

theorem H1_holds : H1 := by
  intro n hn hN he h1 h2
  have hlo : 202 ≤ n := by obtain ⟨k, hk⟩ := he; omega
  exact exists_of_range n hlo hN he h1 h2

theorem main : H1 → H2 → OMA.R_oeis_a401145_R1_H2_R1.H2 := by
  intro h1 h2 n hn he hp1 hp2
  rcases Nat.lt_or_ge 500 n with h | h
  · exact h2 n h he hp1 hp2
  · exact h1 n hn h he hp1 hp2

end OMA.R_oeis_a401145_R1_H2_R1_H2_R1
