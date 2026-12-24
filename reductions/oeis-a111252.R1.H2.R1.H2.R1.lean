import OMAReductions.R_oeis_a111252_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a111252.R1.H2.R1 at k = 350 (cases in [201, 350]). -/

namespace OMA.R_oeis_a111252_R1_H2_R1_H2_R1

private theorem exists_201 (hm : 201 % 3 = 2) (hp : (2 * 201 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 201 ^ 2 < p ∧ p < (201 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_202 (hm : 202 % 3 = 2) (hp : (2 * 202 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 202 ^ 2 < p ∧ p < (202 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_203 (hm : 203 % 3 = 2) (hp : (2 * 203 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 203 ^ 2 < p ∧ p < (203 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_204 (hm : 204 % 3 = 2) (hp : (2 * 204 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 204 ^ 2 < p ∧ p < (204 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_205 (hm : 205 % 3 = 2) (hp : (2 * 205 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 205 ^ 2 < p ∧ p < (205 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_206 (hm : 206 % 3 = 2) (hp : (2 * 206 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 206 ^ 2 < p ∧ p < (206 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_207 (hm : 207 % 3 = 2) (hp : (2 * 207 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 207 ^ 2 < p ∧ p < (207 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_208 (hm : 208 % 3 = 2) (hp : (2 * 208 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 208 ^ 2 < p ∧ p < (208 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_209 (hm : 209 % 3 = 2) (hp : (2 * 209 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 209 ^ 2 < p ∧ p < (209 + 1) ^ 2 :=
  ⟨43691, by norm_num, by norm_num, by norm_num⟩
private theorem exists_210 (hm : 210 % 3 = 2) (hp : (2 * 210 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 210 ^ 2 < p ∧ p < (210 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_211 (hm : 211 % 3 = 2) (hp : (2 * 211 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 211 ^ 2 < p ∧ p < (211 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_212 (hm : 212 % 3 = 2) (hp : (2 * 212 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 212 ^ 2 < p ∧ p < (212 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_213 (hm : 213 % 3 = 2) (hp : (2 * 213 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 213 ^ 2 < p ∧ p < (213 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_214 (hm : 214 % 3 = 2) (hp : (2 * 214 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 214 ^ 2 < p ∧ p < (214 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_215 (hm : 215 % 3 = 2) (hp : (2 * 215 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 215 ^ 2 < p ∧ p < (215 + 1) ^ 2 :=
  ⟨46229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_216 (hm : 216 % 3 = 2) (hp : (2 * 216 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 216 ^ 2 < p ∧ p < (216 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_217 (hm : 217 % 3 = 2) (hp : (2 * 217 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 217 ^ 2 < p ∧ p < (217 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_218 (hm : 218 % 3 = 2) (hp : (2 * 218 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 218 ^ 2 < p ∧ p < (218 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_219 (hm : 219 % 3 = 2) (hp : (2 * 219 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 219 ^ 2 < p ∧ p < (219 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_220 (hm : 220 % 3 = 2) (hp : (2 * 220 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 220 ^ 2 < p ∧ p < (220 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_221 (hm : 221 % 3 = 2) (hp : (2 * 221 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 221 ^ 2 < p ∧ p < (221 + 1) ^ 2 :=
  ⟨48847, by norm_num, by norm_num, by norm_num⟩
private theorem exists_222 (hm : 222 % 3 = 2) (hp : (2 * 222 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 222 ^ 2 < p ∧ p < (222 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_223 (hm : 223 % 3 = 2) (hp : (2 * 223 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 223 ^ 2 < p ∧ p < (223 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_224 (hm : 224 % 3 = 2) (hp : (2 * 224 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 224 ^ 2 < p ∧ p < (224 + 1) ^ 2 :=
  ⟨50177, by norm_num, by norm_num, by norm_num⟩
private theorem exists_225 (hm : 225 % 3 = 2) (hp : (2 * 225 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 225 ^ 2 < p ∧ p < (225 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_226 (hm : 226 % 3 = 2) (hp : (2 * 226 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 226 ^ 2 < p ∧ p < (226 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_227 (hm : 227 % 3 = 2) (hp : (2 * 227 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 227 ^ 2 < p ∧ p < (227 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_228 (hm : 228 % 3 = 2) (hp : (2 * 228 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 228 ^ 2 < p ∧ p < (228 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_229 (hm : 229 % 3 = 2) (hp : (2 * 229 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 229 ^ 2 < p ∧ p < (229 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_230 (hm : 230 % 3 = 2) (hp : (2 * 230 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 230 ^ 2 < p ∧ p < (230 + 1) ^ 2 :=
  ⟨52901, by norm_num, by norm_num, by norm_num⟩
private theorem exists_231 (hm : 231 % 3 = 2) (hp : (2 * 231 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 231 ^ 2 < p ∧ p < (231 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_232 (hm : 232 % 3 = 2) (hp : (2 * 232 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 232 ^ 2 < p ∧ p < (232 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_233 (hm : 233 % 3 = 2) (hp : (2 * 233 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 233 ^ 2 < p ∧ p < (233 + 1) ^ 2 :=
  ⟨54293, by norm_num, by norm_num, by norm_num⟩
private theorem exists_234 (hm : 234 % 3 = 2) (hp : (2 * 234 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 234 ^ 2 < p ∧ p < (234 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_235 (hm : 235 % 3 = 2) (hp : (2 * 235 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 235 ^ 2 < p ∧ p < (235 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_236 (hm : 236 % 3 = 2) (hp : (2 * 236 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 236 ^ 2 < p ∧ p < (236 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_237 (hm : 237 % 3 = 2) (hp : (2 * 237 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 237 ^ 2 < p ∧ p < (237 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_238 (hm : 238 % 3 = 2) (hp : (2 * 238 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 238 ^ 2 < p ∧ p < (238 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_239 (hm : 239 % 3 = 2) (hp : (2 * 239 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 239 ^ 2 < p ∧ p < (239 + 1) ^ 2 :=
  ⟨57131, by norm_num, by norm_num, by norm_num⟩
private theorem exists_240 (hm : 240 % 3 = 2) (hp : (2 * 240 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 240 ^ 2 < p ∧ p < (240 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_241 (hm : 241 % 3 = 2) (hp : (2 * 241 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 241 ^ 2 < p ∧ p < (241 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_242 (hm : 242 % 3 = 2) (hp : (2 * 242 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 242 ^ 2 < p ∧ p < (242 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_243 (hm : 243 % 3 = 2) (hp : (2 * 243 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 243 ^ 2 < p ∧ p < (243 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_244 (hm : 244 % 3 = 2) (hp : (2 * 244 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 244 ^ 2 < p ∧ p < (244 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_245 (hm : 245 % 3 = 2) (hp : (2 * 245 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 245 ^ 2 < p ∧ p < (245 + 1) ^ 2 :=
  ⟨60029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_246 (hm : 246 % 3 = 2) (hp : (2 * 246 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 246 ^ 2 < p ∧ p < (246 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_247 (hm : 247 % 3 = 2) (hp : (2 * 247 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 247 ^ 2 < p ∧ p < (247 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_248 (hm : 248 % 3 = 2) (hp : (2 * 248 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 248 ^ 2 < p ∧ p < (248 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_249 (hm : 249 % 3 = 2) (hp : (2 * 249 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 249 ^ 2 < p ∧ p < (249 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_250 (hm : 250 % 3 = 2) (hp : (2 * 250 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 250 ^ 2 < p ∧ p < (250 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_251 (hm : 251 % 3 = 2) (hp : (2 * 251 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 251 ^ 2 < p ∧ p < (251 + 1) ^ 2 :=
  ⟨63029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_252 (hm : 252 % 3 = 2) (hp : (2 * 252 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 252 ^ 2 < p ∧ p < (252 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_253 (hm : 253 % 3 = 2) (hp : (2 * 253 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 253 ^ 2 < p ∧ p < (253 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_254 (hm : 254 % 3 = 2) (hp : (2 * 254 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 254 ^ 2 < p ∧ p < (254 + 1) ^ 2 :=
  ⟨64553, by norm_num, by norm_num, by norm_num⟩
private theorem exists_255 (hm : 255 % 3 = 2) (hp : (2 * 255 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 255 ^ 2 < p ∧ p < (255 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_256 (hm : 256 % 3 = 2) (hp : (2 * 256 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 256 ^ 2 < p ∧ p < (256 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_257 (hm : 257 % 3 = 2) (hp : (2 * 257 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 257 ^ 2 < p ∧ p < (257 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_258 (hm : 258 % 3 = 2) (hp : (2 * 258 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 258 ^ 2 < p ∧ p < (258 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_259 (hm : 259 % 3 = 2) (hp : (2 * 259 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 259 ^ 2 < p ∧ p < (259 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_260 (hm : 260 % 3 = 2) (hp : (2 * 260 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 260 ^ 2 < p ∧ p < (260 + 1) ^ 2 :=
  ⟨67601, by norm_num, by norm_num, by norm_num⟩
private theorem exists_261 (hm : 261 % 3 = 2) (hp : (2 * 261 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 261 ^ 2 < p ∧ p < (261 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_262 (hm : 262 % 3 = 2) (hp : (2 * 262 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 262 ^ 2 < p ∧ p < (262 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_263 (hm : 263 % 3 = 2) (hp : (2 * 263 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 263 ^ 2 < p ∧ p < (263 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_264 (hm : 264 % 3 = 2) (hp : (2 * 264 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 264 ^ 2 < p ∧ p < (264 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_265 (hm : 265 % 3 = 2) (hp : (2 * 265 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 265 ^ 2 < p ∧ p < (265 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_266 (hm : 266 % 3 = 2) (hp : (2 * 266 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 266 ^ 2 < p ∧ p < (266 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_267 (hm : 267 % 3 = 2) (hp : (2 * 267 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 267 ^ 2 < p ∧ p < (267 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_268 (hm : 268 % 3 = 2) (hp : (2 * 268 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 268 ^ 2 < p ∧ p < (268 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_269 (hm : 269 % 3 = 2) (hp : (2 * 269 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 269 ^ 2 < p ∧ p < (269 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_270 (hm : 270 % 3 = 2) (hp : (2 * 270 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 270 ^ 2 < p ∧ p < (270 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_271 (hm : 271 % 3 = 2) (hp : (2 * 271 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 271 ^ 2 < p ∧ p < (271 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_272 (hm : 272 % 3 = 2) (hp : (2 * 272 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 272 ^ 2 < p ∧ p < (272 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_273 (hm : 273 % 3 = 2) (hp : (2 * 273 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 273 ^ 2 < p ∧ p < (273 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_274 (hm : 274 % 3 = 2) (hp : (2 * 274 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 274 ^ 2 < p ∧ p < (274 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_275 (hm : 275 % 3 = 2) (hp : (2 * 275 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 275 ^ 2 < p ∧ p < (275 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_276 (hm : 276 % 3 = 2) (hp : (2 * 276 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 276 ^ 2 < p ∧ p < (276 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_277 (hm : 277 % 3 = 2) (hp : (2 * 277 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 277 ^ 2 < p ∧ p < (277 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_278 (hm : 278 % 3 = 2) (hp : (2 * 278 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 278 ^ 2 < p ∧ p < (278 + 1) ^ 2 :=
  ⟨77291, by norm_num, by norm_num, by norm_num⟩
private theorem exists_279 (hm : 279 % 3 = 2) (hp : (2 * 279 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 279 ^ 2 < p ∧ p < (279 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_280 (hm : 280 % 3 = 2) (hp : (2 * 280 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 280 ^ 2 < p ∧ p < (280 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_281 (hm : 281 % 3 = 2) (hp : (2 * 281 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 281 ^ 2 < p ∧ p < (281 + 1) ^ 2 :=
  ⟨78977, by norm_num, by norm_num, by norm_num⟩
private theorem exists_282 (hm : 282 % 3 = 2) (hp : (2 * 282 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 282 ^ 2 < p ∧ p < (282 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_283 (hm : 283 % 3 = 2) (hp : (2 * 283 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 283 ^ 2 < p ∧ p < (283 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_284 (hm : 284 % 3 = 2) (hp : (2 * 284 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 284 ^ 2 < p ∧ p < (284 + 1) ^ 2 :=
  ⟨80657, by norm_num, by norm_num, by norm_num⟩
private theorem exists_285 (hm : 285 % 3 = 2) (hp : (2 * 285 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 285 ^ 2 < p ∧ p < (285 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_286 (hm : 286 % 3 = 2) (hp : (2 * 286 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 286 ^ 2 < p ∧ p < (286 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_287 (hm : 287 % 3 = 2) (hp : (2 * 287 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 287 ^ 2 < p ∧ p < (287 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_288 (hm : 288 % 3 = 2) (hp : (2 * 288 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 288 ^ 2 < p ∧ p < (288 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_289 (hm : 289 % 3 = 2) (hp : (2 * 289 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 289 ^ 2 < p ∧ p < (289 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_290 (hm : 290 % 3 = 2) (hp : (2 * 290 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 290 ^ 2 < p ∧ p < (290 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_291 (hm : 291 % 3 = 2) (hp : (2 * 291 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 291 ^ 2 < p ∧ p < (291 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_292 (hm : 292 % 3 = 2) (hp : (2 * 292 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 292 ^ 2 < p ∧ p < (292 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_293 (hm : 293 % 3 = 2) (hp : (2 * 293 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 293 ^ 2 < p ∧ p < (293 + 1) ^ 2 :=
  ⟨85853, by norm_num, by norm_num, by norm_num⟩
private theorem exists_294 (hm : 294 % 3 = 2) (hp : (2 * 294 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 294 ^ 2 < p ∧ p < (294 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_295 (hm : 295 % 3 = 2) (hp : (2 * 295 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 295 ^ 2 < p ∧ p < (295 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_296 (hm : 296 % 3 = 2) (hp : (2 * 296 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 296 ^ 2 < p ∧ p < (296 + 1) ^ 2 :=
  ⟨87623, by norm_num, by norm_num, by norm_num⟩
private theorem exists_297 (hm : 297 % 3 = 2) (hp : (2 * 297 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 297 ^ 2 < p ∧ p < (297 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_298 (hm : 298 % 3 = 2) (hp : (2 * 298 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 298 ^ 2 < p ∧ p < (298 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_299 (hm : 299 % 3 = 2) (hp : (2 * 299 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 299 ^ 2 < p ∧ p < (299 + 1) ^ 2 :=
  ⟨89413, by norm_num, by norm_num, by norm_num⟩
private theorem exists_300 (hm : 300 % 3 = 2) (hp : (2 * 300 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 300 ^ 2 < p ∧ p < (300 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_301 (hm : 301 % 3 = 2) (hp : (2 * 301 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 301 ^ 2 < p ∧ p < (301 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_302 (hm : 302 % 3 = 2) (hp : (2 * 302 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 302 ^ 2 < p ∧ p < (302 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_303 (hm : 303 % 3 = 2) (hp : (2 * 303 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 303 ^ 2 < p ∧ p < (303 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_304 (hm : 304 % 3 = 2) (hp : (2 * 304 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 304 ^ 2 < p ∧ p < (304 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_305 (hm : 305 % 3 = 2) (hp : (2 * 305 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 305 ^ 2 < p ∧ p < (305 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_306 (hm : 306 % 3 = 2) (hp : (2 * 306 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 306 ^ 2 < p ∧ p < (306 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_307 (hm : 307 % 3 = 2) (hp : (2 * 307 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 307 ^ 2 < p ∧ p < (307 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_308 (hm : 308 % 3 = 2) (hp : (2 * 308 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 308 ^ 2 < p ∧ p < (308 + 1) ^ 2 :=
  ⟨94873, by norm_num, by norm_num, by norm_num⟩
private theorem exists_309 (hm : 309 % 3 = 2) (hp : (2 * 309 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 309 ^ 2 < p ∧ p < (309 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_310 (hm : 310 % 3 = 2) (hp : (2 * 310 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 310 ^ 2 < p ∧ p < (310 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_311 (hm : 311 % 3 = 2) (hp : (2 * 311 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 311 ^ 2 < p ∧ p < (311 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_312 (hm : 312 % 3 = 2) (hp : (2 * 312 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 312 ^ 2 < p ∧ p < (312 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_313 (hm : 313 % 3 = 2) (hp : (2 * 313 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 313 ^ 2 < p ∧ p < (313 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_314 (hm : 314 % 3 = 2) (hp : (2 * 314 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 314 ^ 2 < p ∧ p < (314 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_315 (hm : 315 % 3 = 2) (hp : (2 * 315 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 315 ^ 2 < p ∧ p < (315 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_316 (hm : 316 % 3 = 2) (hp : (2 * 316 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 316 ^ 2 < p ∧ p < (316 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_317 (hm : 317 % 3 = 2) (hp : (2 * 317 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 317 ^ 2 < p ∧ p < (317 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_318 (hm : 318 % 3 = 2) (hp : (2 * 318 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 318 ^ 2 < p ∧ p < (318 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_319 (hm : 319 % 3 = 2) (hp : (2 * 319 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 319 ^ 2 < p ∧ p < (319 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_320 (hm : 320 % 3 = 2) (hp : (2 * 320 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 320 ^ 2 < p ∧ p < (320 + 1) ^ 2 :=
  ⟨102407, by norm_num, by norm_num, by norm_num⟩
private theorem exists_321 (hm : 321 % 3 = 2) (hp : (2 * 321 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 321 ^ 2 < p ∧ p < (321 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_322 (hm : 322 % 3 = 2) (hp : (2 * 322 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 322 ^ 2 < p ∧ p < (322 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_323 (hm : 323 % 3 = 2) (hp : (2 * 323 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 323 ^ 2 < p ∧ p < (323 + 1) ^ 2 :=
  ⟨104347, by norm_num, by norm_num, by norm_num⟩
private theorem exists_324 (hm : 324 % 3 = 2) (hp : (2 * 324 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 324 ^ 2 < p ∧ p < (324 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_325 (hm : 325 % 3 = 2) (hp : (2 * 325 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 325 ^ 2 < p ∧ p < (325 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_326 (hm : 326 % 3 = 2) (hp : (2 * 326 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 326 ^ 2 < p ∧ p < (326 + 1) ^ 2 :=
  ⟨106277, by norm_num, by norm_num, by norm_num⟩
private theorem exists_327 (hm : 327 % 3 = 2) (hp : (2 * 327 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 327 ^ 2 < p ∧ p < (327 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_328 (hm : 328 % 3 = 2) (hp : (2 * 328 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 328 ^ 2 < p ∧ p < (328 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_329 (hm : 329 % 3 = 2) (hp : (2 * 329 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 329 ^ 2 < p ∧ p < (329 + 1) ^ 2 :=
  ⟨108247, by norm_num, by norm_num, by norm_num⟩
private theorem exists_330 (hm : 330 % 3 = 2) (hp : (2 * 330 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 330 ^ 2 < p ∧ p < (330 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_331 (hm : 331 % 3 = 2) (hp : (2 * 331 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 331 ^ 2 < p ∧ p < (331 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_332 (hm : 332 % 3 = 2) (hp : (2 * 332 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 332 ^ 2 < p ∧ p < (332 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_333 (hm : 333 % 3 = 2) (hp : (2 * 333 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 333 ^ 2 < p ∧ p < (333 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_334 (hm : 334 % 3 = 2) (hp : (2 * 334 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 334 ^ 2 < p ∧ p < (334 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_335 (hm : 335 % 3 = 2) (hp : (2 * 335 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 335 ^ 2 < p ∧ p < (335 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_336 (hm : 336 % 3 = 2) (hp : (2 * 336 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 336 ^ 2 < p ∧ p < (336 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_337 (hm : 337 % 3 = 2) (hp : (2 * 337 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 337 ^ 2 < p ∧ p < (337 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_338 (hm : 338 % 3 = 2) (hp : (2 * 338 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 338 ^ 2 < p ∧ p < (338 + 1) ^ 2 :=
  ⟨114259, by norm_num, by norm_num, by norm_num⟩
private theorem exists_339 (hm : 339 % 3 = 2) (hp : (2 * 339 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 339 ^ 2 < p ∧ p < (339 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_340 (hm : 340 % 3 = 2) (hp : (2 * 340 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 340 ^ 2 < p ∧ p < (340 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_341 (hm : 341 % 3 = 2) (hp : (2 * 341 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 341 ^ 2 < p ∧ p < (341 + 1) ^ 2 :=
  ⟨116293, by norm_num, by norm_num, by norm_num⟩
private theorem exists_342 (hm : 342 % 3 = 2) (hp : (2 * 342 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 342 ^ 2 < p ∧ p < (342 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_343 (hm : 343 % 3 = 2) (hp : (2 * 343 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 343 ^ 2 < p ∧ p < (343 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_344 (hm : 344 % 3 = 2) (hp : (2 * 344 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 344 ^ 2 < p ∧ p < (344 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_345 (hm : 345 % 3 = 2) (hp : (2 * 345 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 345 ^ 2 < p ∧ p < (345 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_346 (hm : 346 % 3 = 2) (hp : (2 * 346 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 346 ^ 2 < p ∧ p < (346 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_347 (hm : 347 % 3 = 2) (hp : (2 * 347 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 347 ^ 2 < p ∧ p < (347 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_348 (hm : 348 % 3 = 2) (hp : (2 * 348 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 348 ^ 2 < p ∧ p < (348 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_349 (hm : 349 % 3 = 2) (hp : (2 * 349 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 349 ^ 2 < p ∧ p < (349 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_350 (hm : 350 % 3 = 2) (hp : (2 * 350 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 350 ^ 2 < p ∧ p < (350 + 1) ^ 2 :=
  ⟨122501, by norm_num, by norm_num, by norm_num⟩

private theorem block_201_225 (k : ℕ) (hlo : 201 ≤ k) (hhi : k ≤ 225) (h0 : k % 3 = 2) (h1 : (2 * k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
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
  · exact exists_221 h0 h1
  · exact exists_222 h0 h1
  · exact exists_223 h0 h1
  · exact exists_224 h0 h1
  · exact exists_225 h0 h1
private theorem block_226_250 (k : ℕ) (hlo : 226 ≤ k) (hhi : k ≤ 250) (h0 : k % 3 = 2) (h1 : (2 * k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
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
  · exact exists_246 h0 h1
  · exact exists_247 h0 h1
  · exact exists_248 h0 h1
  · exact exists_249 h0 h1
  · exact exists_250 h0 h1
private theorem block_251_275 (k : ℕ) (hlo : 251 ≤ k) (hhi : k ≤ 275) (h0 : k % 3 = 2) (h1 : (2 * k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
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
  · exact exists_271 h0 h1
  · exact exists_272 h0 h1
  · exact exists_273 h0 h1
  · exact exists_274 h0 h1
  · exact exists_275 h0 h1
private theorem block_276_300 (k : ℕ) (hlo : 276 ≤ k) (hhi : k ≤ 300) (h0 : k % 3 = 2) (h1 : (2 * k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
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
  · exact exists_296 h0 h1
  · exact exists_297 h0 h1
  · exact exists_298 h0 h1
  · exact exists_299 h0 h1
  · exact exists_300 h0 h1
private theorem block_301_325 (k : ℕ) (hlo : 301 ≤ k) (hhi : k ≤ 325) (h0 : k % 3 = 2) (h1 : (2 * k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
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
  · exact exists_321 h0 h1
  · exact exists_322 h0 h1
  · exact exists_323 h0 h1
  · exact exists_324 h0 h1
  · exact exists_325 h0 h1
private theorem block_326_350 (k : ℕ) (hlo : 326 ≤ k) (hhi : k ≤ 350) (h0 : k % 3 = 2) (h1 : (2 * k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
  · exact exists_326 h0 h1
  · exact exists_327 h0 h1
  · exact exists_328 h0 h1
  · exact exists_329 h0 h1
  · exact exists_330 h0 h1
  · exact exists_331 h0 h1
  · exact exists_332 h0 h1
  · exact exists_333 h0 h1
  · exact exists_334 h0 h1
  · exact exists_335 h0 h1
  · exact exists_336 h0 h1
  · exact exists_337 h0 h1
  · exact exists_338 h0 h1
  · exact exists_339 h0 h1
  · exact exists_340 h0 h1
  · exact exists_341 h0 h1
  · exact exists_342 h0 h1
  · exact exists_343 h0 h1
  · exact exists_344 h0 h1
  · exact exists_345 h0 h1
  · exact exists_346 h0 h1
  · exact exists_347 h0 h1
  · exact exists_348 h0 h1
  · exact exists_349 h0 h1
  · exact exists_350 h0 h1

private theorem of_range (k : ℕ) (hlo : 201 ≤ k) (hN : k ≤ 350) (h0 : k % 3 = 2) (h1 : (2 * k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
  rcases Nat.lt_or_ge k 226 with h226 | h226
  · exact block_201_225 k hlo (Nat.lt_succ_iff.mp h226) h0 h1
  rcases Nat.lt_or_ge k 251 with h251 | h251
  · exact block_226_250 k h226 (Nat.lt_succ_iff.mp h251) h0 h1
  rcases Nat.lt_or_ge k 276 with h276 | h276
  · exact block_251_275 k h251 (Nat.lt_succ_iff.mp h276) h0 h1
  rcases Nat.lt_or_ge k 301 with h301 | h301
  · exact block_276_300 k h276 (Nat.lt_succ_iff.mp h301) h0 h1
  rcases Nat.lt_or_ge k 326 with h326 | h326
  · exact block_301_325 k h301 (Nat.lt_succ_iff.mp h326) h0 h1
  exact block_326_350 k h326 hN h0 h1

def H1 : Prop := ∀ k : ℕ, 200 < k → k ≤ 350 → k % 3 = 2 → (2 * k + 1).Prime → ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2

def H2 : Prop := ∀ k : ℕ, 350 < k → k % 3 = 2 → (2 * k + 1).Prime → ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2

theorem H1_holds : H1 := by
  intro k hlo hhi h0 h1
  have hl : 201 ≤ k := by omega
  exact of_range k hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a111252_R1_H2_R1.H2 := by
  intro h1 h2 k hlo a0 a1
  by_cases hle : k ≤ 350
  · exact h1 k hlo hle a0 a1
  · exact h2 k (by omega) a0 a1

end OMA.R_oeis_a111252_R1_H2_R1_H2_R1
