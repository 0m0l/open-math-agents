import OMAReductions.R_oeis_a056927_R1_H1_R1
import Mathlib

/-
  Every m with 213 < m ≤ 363 satisfies the leftover claim of oeis-a056927.R1.H1.R1, by explicit witnesses.
  The witnesses come from the same search used for the parent split (63 < m ≤ 213).
  The leftover is every m > 363.
-/

namespace OMA.R_oeis_a056927_R1_H1_R1_H2_R1

private theorem exists_214 (he : Even 214) : ∃ p : ℕ, 214 ^ 2 < p ∧ p < (214 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨45817, by norm_num, by norm_num, by norm_num⟩
private theorem exists_215 (he : Even 215) : ∃ p : ℕ, 215 ^ 2 < p ∧ p < (215 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_216 (he : Even 216) : ∃ p : ℕ, 216 ^ 2 < p ∧ p < (216 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨46663, by norm_num, by norm_num, by norm_num⟩
private theorem exists_217 (he : Even 217) : ∃ p : ℕ, 217 ^ 2 < p ∧ p < (217 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_218 (he : Even 218) : ∃ p : ℕ, 218 ^ 2 < p ∧ p < (218 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨47527, by norm_num, by norm_num, by norm_num⟩
private theorem exists_219 (he : Even 219) : ∃ p : ℕ, 219 ^ 2 < p ∧ p < (219 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_220 (he : Even 220) : ∃ p : ℕ, 220 ^ 2 < p ∧ p < (220 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨48407, by norm_num, by norm_num, by norm_num⟩
private theorem exists_221 (he : Even 221) : ∃ p : ℕ, 221 ^ 2 < p ∧ p < (221 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_222 (he : Even 222) : ∃ p : ℕ, 222 ^ 2 < p ∧ p < (222 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨49297, by norm_num, by norm_num, by norm_num⟩
private theorem exists_223 (he : Even 223) : ∃ p : ℕ, 223 ^ 2 < p ∧ p < (223 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_224 (he : Even 224) : ∃ p : ℕ, 224 ^ 2 < p ∧ p < (224 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨50177, by norm_num, by norm_num, by norm_num⟩
private theorem exists_225 (he : Even 225) : ∃ p : ℕ, 225 ^ 2 < p ∧ p < (225 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_226 (he : Even 226) : ∃ p : ℕ, 226 ^ 2 < p ∧ p < (226 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨51109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_227 (he : Even 227) : ∃ p : ℕ, 227 ^ 2 < p ∧ p < (227 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_228 (he : Even 228) : ∃ p : ℕ, 228 ^ 2 < p ∧ p < (228 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨51991, by norm_num, by norm_num, by norm_num⟩
private theorem exists_229 (he : Even 229) : ∃ p : ℕ, 229 ^ 2 < p ∧ p < (229 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_230 (he : Even 230) : ∃ p : ℕ, 230 ^ 2 < p ∧ p < (230 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨52901, by norm_num, by norm_num, by norm_num⟩
private theorem exists_231 (he : Even 231) : ∃ p : ℕ, 231 ^ 2 < p ∧ p < (231 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_232 (he : Even 232) : ∃ p : ℕ, 232 ^ 2 < p ∧ p < (232 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨53831, by norm_num, by norm_num, by norm_num⟩
private theorem exists_233 (he : Even 233) : ∃ p : ℕ, 233 ^ 2 < p ∧ p < (233 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_234 (he : Even 234) : ∃ p : ℕ, 234 ^ 2 < p ∧ p < (234 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨54767, by norm_num, by norm_num, by norm_num⟩
private theorem exists_235 (he : Even 235) : ∃ p : ℕ, 235 ^ 2 < p ∧ p < (235 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_236 (he : Even 236) : ∃ p : ℕ, 236 ^ 2 < p ∧ p < (236 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨55697, by norm_num, by norm_num, by norm_num⟩
private theorem exists_237 (he : Even 237) : ∃ p : ℕ, 237 ^ 2 < p ∧ p < (237 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_238 (he : Even 238) : ∃ p : ℕ, 238 ^ 2 < p ∧ p < (238 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨56659, by norm_num, by norm_num, by norm_num⟩
private theorem exists_239 (he : Even 239) : ∃ p : ℕ, 239 ^ 2 < p ∧ p < (239 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_240 (he : Even 240) : ∃ p : ℕ, 240 ^ 2 < p ∧ p < (240 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨57601, by norm_num, by norm_num, by norm_num⟩
private theorem exists_241 (he : Even 241) : ∃ p : ℕ, 241 ^ 2 < p ∧ p < (241 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_242 (he : Even 242) : ∃ p : ℕ, 242 ^ 2 < p ∧ p < (242 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨58567, by norm_num, by norm_num, by norm_num⟩
private theorem exists_243 (he : Even 243) : ∃ p : ℕ, 243 ^ 2 < p ∧ p < (243 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_244 (he : Even 244) : ∃ p : ℕ, 244 ^ 2 < p ∧ p < (244 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨59539, by norm_num, by norm_num, by norm_num⟩
private theorem exists_245 (he : Even 245) : ∃ p : ℕ, 245 ^ 2 < p ∧ p < (245 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_246 (he : Even 246) : ∃ p : ℕ, 246 ^ 2 < p ∧ p < (246 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨60521, by norm_num, by norm_num, by norm_num⟩
private theorem exists_247 (he : Even 247) : ∃ p : ℕ, 247 ^ 2 < p ∧ p < (247 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_248 (he : Even 248) : ∃ p : ℕ, 248 ^ 2 < p ∧ p < (248 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨61507, by norm_num, by norm_num, by norm_num⟩
private theorem exists_249 (he : Even 249) : ∃ p : ℕ, 249 ^ 2 < p ∧ p < (249 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_250 (he : Even 250) : ∃ p : ℕ, 250 ^ 2 < p ∧ p < (250 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨62501, by norm_num, by norm_num, by norm_num⟩
private theorem exists_251 (he : Even 251) : ∃ p : ℕ, 251 ^ 2 < p ∧ p < (251 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_252 (he : Even 252) : ∃ p : ℕ, 252 ^ 2 < p ∧ p < (252 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨63521, by norm_num, by norm_num, by norm_num⟩
private theorem exists_253 (he : Even 253) : ∃ p : ℕ, 253 ^ 2 < p ∧ p < (253 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_254 (he : Even 254) : ∃ p : ℕ, 254 ^ 2 < p ∧ p < (254 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨64553, by norm_num, by norm_num, by norm_num⟩
private theorem exists_255 (he : Even 255) : ∃ p : ℕ, 255 ^ 2 < p ∧ p < (255 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_256 (he : Even 256) : ∃ p : ℕ, 256 ^ 2 < p ∧ p < (256 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨65537, by norm_num, by norm_num, by norm_num⟩
private theorem exists_257 (he : Even 257) : ∃ p : ℕ, 257 ^ 2 < p ∧ p < (257 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_258 (he : Even 258) : ∃ p : ℕ, 258 ^ 2 < p ∧ p < (258 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨66569, by norm_num, by norm_num, by norm_num⟩
private theorem exists_259 (he : Even 259) : ∃ p : ℕ, 259 ^ 2 < p ∧ p < (259 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_260 (he : Even 260) : ∃ p : ℕ, 260 ^ 2 < p ∧ p < (260 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨67601, by norm_num, by norm_num, by norm_num⟩
private theorem exists_261 (he : Even 261) : ∃ p : ℕ, 261 ^ 2 < p ∧ p < (261 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_262 (he : Even 262) : ∃ p : ℕ, 262 ^ 2 < p ∧ p < (262 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨68659, by norm_num, by norm_num, by norm_num⟩
private theorem exists_263 (he : Even 263) : ∃ p : ℕ, 263 ^ 2 < p ∧ p < (263 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_264 (he : Even 264) : ∃ p : ℕ, 264 ^ 2 < p ∧ p < (264 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨69697, by norm_num, by norm_num, by norm_num⟩
private theorem exists_265 (he : Even 265) : ∃ p : ℕ, 265 ^ 2 < p ∧ p < (265 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_266 (he : Even 266) : ∃ p : ℕ, 266 ^ 2 < p ∧ p < (266 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨70769, by norm_num, by norm_num, by norm_num⟩
private theorem exists_267 (he : Even 267) : ∃ p : ℕ, 267 ^ 2 < p ∧ p < (267 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_268 (he : Even 268) : ∃ p : ℕ, 268 ^ 2 < p ∧ p < (268 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨71837, by norm_num, by norm_num, by norm_num⟩
private theorem exists_269 (he : Even 269) : ∃ p : ℕ, 269 ^ 2 < p ∧ p < (269 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_270 (he : Even 270) : ∃ p : ℕ, 270 ^ 2 < p ∧ p < (270 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨72901, by norm_num, by norm_num, by norm_num⟩
private theorem exists_271 (he : Even 271) : ∃ p : ℕ, 271 ^ 2 < p ∧ p < (271 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_272 (he : Even 272) : ∃ p : ℕ, 272 ^ 2 < p ∧ p < (272 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨73999, by norm_num, by norm_num, by norm_num⟩
private theorem exists_273 (he : Even 273) : ∃ p : ℕ, 273 ^ 2 < p ∧ p < (273 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_274 (he : Even 274) : ∃ p : ℕ, 274 ^ 2 < p ∧ p < (274 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨75079, by norm_num, by norm_num, by norm_num⟩
private theorem exists_275 (he : Even 275) : ∃ p : ℕ, 275 ^ 2 < p ∧ p < (275 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_276 (he : Even 276) : ∃ p : ℕ, 276 ^ 2 < p ∧ p < (276 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨76207, by norm_num, by norm_num, by norm_num⟩
private theorem exists_277 (he : Even 277) : ∃ p : ℕ, 277 ^ 2 < p ∧ p < (277 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_278 (he : Even 278) : ∃ p : ℕ, 278 ^ 2 < p ∧ p < (278 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨77291, by norm_num, by norm_num, by norm_num⟩
private theorem exists_279 (he : Even 279) : ∃ p : ℕ, 279 ^ 2 < p ∧ p < (279 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_280 (he : Even 280) : ∃ p : ℕ, 280 ^ 2 < p ∧ p < (280 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨78401, by norm_num, by norm_num, by norm_num⟩
private theorem exists_281 (he : Even 281) : ∃ p : ℕ, 281 ^ 2 < p ∧ p < (281 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_282 (he : Even 282) : ∃ p : ℕ, 282 ^ 2 < p ∧ p < (282 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨79531, by norm_num, by norm_num, by norm_num⟩
private theorem exists_283 (he : Even 283) : ∃ p : ℕ, 283 ^ 2 < p ∧ p < (283 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_284 (he : Even 284) : ∃ p : ℕ, 284 ^ 2 < p ∧ p < (284 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨80657, by norm_num, by norm_num, by norm_num⟩
private theorem exists_285 (he : Even 285) : ∃ p : ℕ, 285 ^ 2 < p ∧ p < (285 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_286 (he : Even 286) : ∃ p : ℕ, 286 ^ 2 < p ∧ p < (286 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨81799, by norm_num, by norm_num, by norm_num⟩
private theorem exists_287 (he : Even 287) : ∃ p : ℕ, 287 ^ 2 < p ∧ p < (287 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_288 (he : Even 288) : ∃ p : ℕ, 288 ^ 2 < p ∧ p < (288 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨82963, by norm_num, by norm_num, by norm_num⟩
private theorem exists_289 (he : Even 289) : ∃ p : ℕ, 289 ^ 2 < p ∧ p < (289 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_290 (he : Even 290) : ∃ p : ℕ, 290 ^ 2 < p ∧ p < (290 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨84121, by norm_num, by norm_num, by norm_num⟩
private theorem exists_291 (he : Even 291) : ∃ p : ℕ, 291 ^ 2 < p ∧ p < (291 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_292 (he : Even 292) : ∃ p : ℕ, 292 ^ 2 < p ∧ p < (292 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨85297, by norm_num, by norm_num, by norm_num⟩
private theorem exists_293 (he : Even 293) : ∃ p : ℕ, 293 ^ 2 < p ∧ p < (293 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_294 (he : Even 294) : ∃ p : ℕ, 294 ^ 2 < p ∧ p < (294 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨86441, by norm_num, by norm_num, by norm_num⟩
private theorem exists_295 (he : Even 295) : ∃ p : ℕ, 295 ^ 2 < p ∧ p < (295 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_296 (he : Even 296) : ∃ p : ℕ, 296 ^ 2 < p ∧ p < (296 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨87623, by norm_num, by norm_num, by norm_num⟩
private theorem exists_297 (he : Even 297) : ∃ p : ℕ, 297 ^ 2 < p ∧ p < (297 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_298 (he : Even 298) : ∃ p : ℕ, 298 ^ 2 < p ∧ p < (298 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨88807, by norm_num, by norm_num, by norm_num⟩
private theorem exists_299 (he : Even 299) : ∃ p : ℕ, 299 ^ 2 < p ∧ p < (299 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_300 (he : Even 300) : ∃ p : ℕ, 300 ^ 2 < p ∧ p < (300 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨90001, by norm_num, by norm_num, by norm_num⟩
private theorem exists_301 (he : Even 301) : ∃ p : ℕ, 301 ^ 2 < p ∧ p < (301 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_302 (he : Even 302) : ∃ p : ℕ, 302 ^ 2 < p ∧ p < (302 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨91229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_303 (he : Even 303) : ∃ p : ℕ, 303 ^ 2 < p ∧ p < (303 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_304 (he : Even 304) : ∃ p : ℕ, 304 ^ 2 < p ∧ p < (304 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨92419, by norm_num, by norm_num, by norm_num⟩
private theorem exists_305 (he : Even 305) : ∃ p : ℕ, 305 ^ 2 < p ∧ p < (305 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_306 (he : Even 306) : ∃ p : ℕ, 306 ^ 2 < p ∧ p < (306 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨93637, by norm_num, by norm_num, by norm_num⟩
private theorem exists_307 (he : Even 307) : ∃ p : ℕ, 307 ^ 2 < p ∧ p < (307 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_308 (he : Even 308) : ∃ p : ℕ, 308 ^ 2 < p ∧ p < (308 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨94873, by norm_num, by norm_num, by norm_num⟩
private theorem exists_309 (he : Even 309) : ∃ p : ℕ, 309 ^ 2 < p ∧ p < (309 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_310 (he : Even 310) : ∃ p : ℕ, 310 ^ 2 < p ∧ p < (310 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨96137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_311 (he : Even 311) : ∃ p : ℕ, 311 ^ 2 < p ∧ p < (311 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_312 (he : Even 312) : ∃ p : ℕ, 312 ^ 2 < p ∧ p < (312 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨97367, by norm_num, by norm_num, by norm_num⟩
private theorem exists_313 (he : Even 313) : ∃ p : ℕ, 313 ^ 2 < p ∧ p < (313 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_314 (he : Even 314) : ∃ p : ℕ, 314 ^ 2 < p ∧ p < (314 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨98597, by norm_num, by norm_num, by norm_num⟩
private theorem exists_315 (he : Even 315) : ∃ p : ℕ, 315 ^ 2 < p ∧ p < (315 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_316 (he : Even 316) : ∃ p : ℕ, 316 ^ 2 < p ∧ p < (316 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨99859, by norm_num, by norm_num, by norm_num⟩
private theorem exists_317 (he : Even 317) : ∃ p : ℕ, 317 ^ 2 < p ∧ p < (317 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_318 (he : Even 318) : ∃ p : ℕ, 318 ^ 2 < p ∧ p < (318 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨101141, by norm_num, by norm_num, by norm_num⟩
private theorem exists_319 (he : Even 319) : ∃ p : ℕ, 319 ^ 2 < p ∧ p < (319 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_320 (he : Even 320) : ∃ p : ℕ, 320 ^ 2 < p ∧ p < (320 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨102407, by norm_num, by norm_num, by norm_num⟩
private theorem exists_321 (he : Even 321) : ∃ p : ℕ, 321 ^ 2 < p ∧ p < (321 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_322 (he : Even 322) : ∃ p : ℕ, 322 ^ 2 < p ∧ p < (322 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨103687, by norm_num, by norm_num, by norm_num⟩
private theorem exists_323 (he : Even 323) : ∃ p : ℕ, 323 ^ 2 < p ∧ p < (323 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_324 (he : Even 324) : ∃ p : ℕ, 324 ^ 2 < p ∧ p < (324 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨104987, by norm_num, by norm_num, by norm_num⟩
private theorem exists_325 (he : Even 325) : ∃ p : ℕ, 325 ^ 2 < p ∧ p < (325 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_326 (he : Even 326) : ∃ p : ℕ, 326 ^ 2 < p ∧ p < (326 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨106277, by norm_num, by norm_num, by norm_num⟩
private theorem exists_327 (he : Even 327) : ∃ p : ℕ, 327 ^ 2 < p ∧ p < (327 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_328 (he : Even 328) : ∃ p : ℕ, 328 ^ 2 < p ∧ p < (328 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨107599, by norm_num, by norm_num, by norm_num⟩
private theorem exists_329 (he : Even 329) : ∃ p : ℕ, 329 ^ 2 < p ∧ p < (329 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_330 (he : Even 330) : ∃ p : ℕ, 330 ^ 2 < p ∧ p < (330 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨108907, by norm_num, by norm_num, by norm_num⟩
private theorem exists_331 (he : Even 331) : ∃ p : ℕ, 331 ^ 2 < p ∧ p < (331 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_332 (he : Even 332) : ∃ p : ℕ, 332 ^ 2 < p ∧ p < (332 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨110233, by norm_num, by norm_num, by norm_num⟩
private theorem exists_333 (he : Even 333) : ∃ p : ℕ, 333 ^ 2 < p ∧ p < (333 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_334 (he : Even 334) : ∃ p : ℕ, 334 ^ 2 < p ∧ p < (334 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨111577, by norm_num, by norm_num, by norm_num⟩
private theorem exists_335 (he : Even 335) : ∃ p : ℕ, 335 ^ 2 < p ∧ p < (335 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_336 (he : Even 336) : ∃ p : ℕ, 336 ^ 2 < p ∧ p < (336 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨112901, by norm_num, by norm_num, by norm_num⟩
private theorem exists_337 (he : Even 337) : ∃ p : ℕ, 337 ^ 2 < p ∧ p < (337 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_338 (he : Even 338) : ∃ p : ℕ, 338 ^ 2 < p ∧ p < (338 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨114259, by norm_num, by norm_num, by norm_num⟩
private theorem exists_339 (he : Even 339) : ∃ p : ℕ, 339 ^ 2 < p ∧ p < (339 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_340 (he : Even 340) : ∃ p : ℕ, 340 ^ 2 < p ∧ p < (340 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨115601, by norm_num, by norm_num, by norm_num⟩
private theorem exists_341 (he : Even 341) : ∃ p : ℕ, 341 ^ 2 < p ∧ p < (341 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_342 (he : Even 342) : ∃ p : ℕ, 342 ^ 2 < p ∧ p < (342 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨116969, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343 (he : Even 343) : ∃ p : ℕ, 343 ^ 2 < p ∧ p < (343 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_344 (he : Even 344) : ∃ p : ℕ, 344 ^ 2 < p ∧ p < (344 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨118343, by norm_num, by norm_num, by norm_num⟩
private theorem exists_345 (he : Even 345) : ∃ p : ℕ, 345 ^ 2 < p ∧ p < (345 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_346 (he : Even 346) : ∃ p : ℕ, 346 ^ 2 < p ∧ p < (346 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨119723, by norm_num, by norm_num, by norm_num⟩
private theorem exists_347 (he : Even 347) : ∃ p : ℕ, 347 ^ 2 < p ∧ p < (347 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_348 (he : Even 348) : ∃ p : ℕ, 348 ^ 2 < p ∧ p < (348 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨121123, by norm_num, by norm_num, by norm_num⟩
private theorem exists_349 (he : Even 349) : ∃ p : ℕ, 349 ^ 2 < p ∧ p < (349 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_350 (he : Even 350) : ∃ p : ℕ, 350 ^ 2 < p ∧ p < (350 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨122501, by norm_num, by norm_num, by norm_num⟩
private theorem exists_351 (he : Even 351) : ∃ p : ℕ, 351 ^ 2 < p ∧ p < (351 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_352 (he : Even 352) : ∃ p : ℕ, 352 ^ 2 < p ∧ p < (352 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨123911, by norm_num, by norm_num, by norm_num⟩
private theorem exists_353 (he : Even 353) : ∃ p : ℕ, 353 ^ 2 < p ∧ p < (353 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_354 (he : Even 354) : ∃ p : ℕ, 354 ^ 2 < p ∧ p < (354 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨125329, by norm_num, by norm_num, by norm_num⟩
private theorem exists_355 (he : Even 355) : ∃ p : ℕ, 355 ^ 2 < p ∧ p < (355 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_356 (he : Even 356) : ∃ p : ℕ, 356 ^ 2 < p ∧ p < (356 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨126739, by norm_num, by norm_num, by norm_num⟩
private theorem exists_357 (he : Even 357) : ∃ p : ℕ, 357 ^ 2 < p ∧ p < (357 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_358 (he : Even 358) : ∃ p : ℕ, 358 ^ 2 < p ∧ p < (358 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨128173, by norm_num, by norm_num, by norm_num⟩
private theorem exists_359 (he : Even 359) : ∃ p : ℕ, 359 ^ 2 < p ∧ p < (359 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_360 (he : Even 360) : ∃ p : ℕ, 360 ^ 2 < p ∧ p < (360 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨129607, by norm_num, by norm_num, by norm_num⟩
private theorem exists_361 (he : Even 361) : ∃ p : ℕ, 361 ^ 2 < p ∧ p < (361 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_362 (he : Even 362) : ∃ p : ℕ, 362 ^ 2 < p ∧ p < (362 + 1) ^ 2 ∧ Nat.Prime p :=
  ⟨131059, by norm_num, by norm_num, by norm_num⟩
private theorem exists_363 (he : Even 363) : ∃ p : ℕ, 363 ^ 2 < p ∧ p < (363 + 1) ^ 2 ∧ Nat.Prime p :=
  absurd he (by decide)
private theorem exists_block_214_233 (m : ℕ) (hlo : 214 ≤ m) (hhi : m ≤ 233) (he : Even m) :
    ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p := by
  interval_cases m
  · exact exists_214 he
  · exact exists_215 he
  · exact exists_216 he
  · exact exists_217 he
  · exact exists_218 he
  · exact exists_219 he
  · exact exists_220 he
  · exact exists_221 he
  · exact exists_222 he
  · exact exists_223 he
  · exact exists_224 he
  · exact exists_225 he
  · exact exists_226 he
  · exact exists_227 he
  · exact exists_228 he
  · exact exists_229 he
  · exact exists_230 he
  · exact exists_231 he
  · exact exists_232 he
  · exact exists_233 he
private theorem exists_block_234_253 (m : ℕ) (hlo : 234 ≤ m) (hhi : m ≤ 253) (he : Even m) :
    ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p := by
  interval_cases m
  · exact exists_234 he
  · exact exists_235 he
  · exact exists_236 he
  · exact exists_237 he
  · exact exists_238 he
  · exact exists_239 he
  · exact exists_240 he
  · exact exists_241 he
  · exact exists_242 he
  · exact exists_243 he
  · exact exists_244 he
  · exact exists_245 he
  · exact exists_246 he
  · exact exists_247 he
  · exact exists_248 he
  · exact exists_249 he
  · exact exists_250 he
  · exact exists_251 he
  · exact exists_252 he
  · exact exists_253 he
private theorem exists_block_254_273 (m : ℕ) (hlo : 254 ≤ m) (hhi : m ≤ 273) (he : Even m) :
    ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p := by
  interval_cases m
  · exact exists_254 he
  · exact exists_255 he
  · exact exists_256 he
  · exact exists_257 he
  · exact exists_258 he
  · exact exists_259 he
  · exact exists_260 he
  · exact exists_261 he
  · exact exists_262 he
  · exact exists_263 he
  · exact exists_264 he
  · exact exists_265 he
  · exact exists_266 he
  · exact exists_267 he
  · exact exists_268 he
  · exact exists_269 he
  · exact exists_270 he
  · exact exists_271 he
  · exact exists_272 he
  · exact exists_273 he
private theorem exists_block_274_293 (m : ℕ) (hlo : 274 ≤ m) (hhi : m ≤ 293) (he : Even m) :
    ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p := by
  interval_cases m
  · exact exists_274 he
  · exact exists_275 he
  · exact exists_276 he
  · exact exists_277 he
  · exact exists_278 he
  · exact exists_279 he
  · exact exists_280 he
  · exact exists_281 he
  · exact exists_282 he
  · exact exists_283 he
  · exact exists_284 he
  · exact exists_285 he
  · exact exists_286 he
  · exact exists_287 he
  · exact exists_288 he
  · exact exists_289 he
  · exact exists_290 he
  · exact exists_291 he
  · exact exists_292 he
  · exact exists_293 he
private theorem exists_block_294_313 (m : ℕ) (hlo : 294 ≤ m) (hhi : m ≤ 313) (he : Even m) :
    ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p := by
  interval_cases m
  · exact exists_294 he
  · exact exists_295 he
  · exact exists_296 he
  · exact exists_297 he
  · exact exists_298 he
  · exact exists_299 he
  · exact exists_300 he
  · exact exists_301 he
  · exact exists_302 he
  · exact exists_303 he
  · exact exists_304 he
  · exact exists_305 he
  · exact exists_306 he
  · exact exists_307 he
  · exact exists_308 he
  · exact exists_309 he
  · exact exists_310 he
  · exact exists_311 he
  · exact exists_312 he
  · exact exists_313 he
private theorem exists_block_314_333 (m : ℕ) (hlo : 314 ≤ m) (hhi : m ≤ 333) (he : Even m) :
    ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p := by
  interval_cases m
  · exact exists_314 he
  · exact exists_315 he
  · exact exists_316 he
  · exact exists_317 he
  · exact exists_318 he
  · exact exists_319 he
  · exact exists_320 he
  · exact exists_321 he
  · exact exists_322 he
  · exact exists_323 he
  · exact exists_324 he
  · exact exists_325 he
  · exact exists_326 he
  · exact exists_327 he
  · exact exists_328 he
  · exact exists_329 he
  · exact exists_330 he
  · exact exists_331 he
  · exact exists_332 he
  · exact exists_333 he
private theorem exists_block_334_353 (m : ℕ) (hlo : 334 ≤ m) (hhi : m ≤ 353) (he : Even m) :
    ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p := by
  interval_cases m
  · exact exists_334 he
  · exact exists_335 he
  · exact exists_336 he
  · exact exists_337 he
  · exact exists_338 he
  · exact exists_339 he
  · exact exists_340 he
  · exact exists_341 he
  · exact exists_342 he
  · exact exists_343 he
  · exact exists_344 he
  · exact exists_345 he
  · exact exists_346 he
  · exact exists_347 he
  · exact exists_348 he
  · exact exists_349 he
  · exact exists_350 he
  · exact exists_351 he
  · exact exists_352 he
  · exact exists_353 he
private theorem exists_block_354_363 (m : ℕ) (hlo : 354 ≤ m) (hhi : m ≤ 363) (he : Even m) :
    ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p := by
  interval_cases m
  · exact exists_354 he
  · exact exists_355 he
  · exact exists_356 he
  · exact exists_357 he
  · exact exists_358 he
  · exact exists_359 he
  · exact exists_360 he
  · exact exists_361 he
  · exact exists_362 he
  · exact exists_363 he

private theorem exists_of_range (m : ℕ) (hn : 213 < m) (hN : m ≤ 363) (he : Even m) :
    ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p := by
  rcases Nat.lt_or_ge m 234 with h234 | h234
  · exact exists_block_214_233 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h234) he
  rcases Nat.lt_or_ge m 254 with h254 | h254
  · exact exists_block_234_253 m h234 (Nat.lt_succ_iff.mp h254) he
  rcases Nat.lt_or_ge m 274 with h274 | h274
  · exact exists_block_254_273 m h254 (Nat.lt_succ_iff.mp h274) he
  rcases Nat.lt_or_ge m 294 with h294 | h294
  · exact exists_block_274_293 m h274 (Nat.lt_succ_iff.mp h294) he
  rcases Nat.lt_or_ge m 314 with h314 | h314
  · exact exists_block_294_313 m h294 (Nat.lt_succ_iff.mp h314) he
  rcases Nat.lt_or_ge m 334 with h334 | h334
  · exact exists_block_314_333 m h314 (Nat.lt_succ_iff.mp h334) he
  rcases Nat.lt_or_ge m 354 with h354 | h354
  · exact exists_block_334_353 m h334 (Nat.lt_succ_iff.mp h354) he
  exact exists_block_354_363 m h354 hN he

def H1 : Prop :=
  ∀ m : ℕ, 213 < m → m ≤ 363 → Even m → ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p

def H2 : Prop :=
  ∀ m : ℕ, 363 < m → Even m → ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p

theorem H1_holds : H1 := by
  intro m hn hN he
  exact exists_of_range m hn hN he

theorem main : H1 → H2 → OMA.R_oeis_a056927_R1_H1_R1.H2 := by
  intro h1 h2 m hl he
  rcases Nat.lt_or_ge 363 m with h | h
  · exact h2 m h he
  · exact h1 m hl h he

end OMA.R_oeis_a056927_R1_H1_R1_H2_R1
