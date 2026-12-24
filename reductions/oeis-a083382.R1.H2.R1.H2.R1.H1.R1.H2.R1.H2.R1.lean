import OMAReductions.R_oeis_a083382_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-
  Explicit prime witnesses for 231 ≤ m ≤ 380 of H2 of oeis-a083382.R1.H2.R1.H2.R1.H1.R1.H2.R1.
  The leftover is the same statement for m > 380.
-/

namespace OMA.R_oeis_a083382_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

private theorem exists_231 : ∃ p : ℕ, p.Prime ∧ (231 - 1) * 231 < p ∧ p < 231 * 231 :=
  ⟨53147, by norm_num, by norm_num, by norm_num⟩
private theorem exists_232 : ∃ p : ℕ, p.Prime ∧ (232 - 1) * 232 < p ∧ p < 232 * 232 :=
  ⟨53593, by norm_num, by norm_num, by norm_num⟩
private theorem exists_233 : ∃ p : ℕ, p.Prime ∧ (233 - 1) * 233 < p ∧ p < 233 * 233 :=
  ⟨54059, by norm_num, by norm_num, by norm_num⟩
private theorem exists_234 : ∃ p : ℕ, p.Prime ∧ (234 - 1) * 234 < p ∧ p < 234 * 234 :=
  ⟨54539, by norm_num, by norm_num, by norm_num⟩
private theorem exists_235 : ∃ p : ℕ, p.Prime ∧ (235 - 1) * 235 < p ∧ p < 235 * 235 :=
  ⟨55001, by norm_num, by norm_num, by norm_num⟩
private theorem exists_236 : ∃ p : ℕ, p.Prime ∧ (236 - 1) * 236 < p ∧ p < 236 * 236 :=
  ⟨55469, by norm_num, by norm_num, by norm_num⟩
private theorem exists_237 : ∃ p : ℕ, p.Prime ∧ (237 - 1) * 237 < p ∧ p < 237 * 237 :=
  ⟨55933, by norm_num, by norm_num, by norm_num⟩
private theorem exists_238 : ∃ p : ℕ, p.Prime ∧ (238 - 1) * 238 < p ∧ p < 238 * 238 :=
  ⟨56417, by norm_num, by norm_num, by norm_num⟩
private theorem exists_239 : ∃ p : ℕ, p.Prime ∧ (239 - 1) * 239 < p ∧ p < 239 * 239 :=
  ⟨56891, by norm_num, by norm_num, by norm_num⟩
private theorem exists_240 : ∃ p : ℕ, p.Prime ∧ (240 - 1) * 240 < p ∧ p < 240 * 240 :=
  ⟨57367, by norm_num, by norm_num, by norm_num⟩
private theorem exists_241 : ∃ p : ℕ, p.Prime ∧ (241 - 1) * 241 < p ∧ p < 241 * 241 :=
  ⟨57847, by norm_num, by norm_num, by norm_num⟩
private theorem exists_242 : ∃ p : ℕ, p.Prime ∧ (242 - 1) * 242 < p ∧ p < 242 * 242 :=
  ⟨58337, by norm_num, by norm_num, by norm_num⟩
private theorem exists_243 : ∃ p : ℕ, p.Prime ∧ (243 - 1) * 243 < p ∧ p < 243 * 243 :=
  ⟨58831, by norm_num, by norm_num, by norm_num⟩
private theorem exists_244 : ∃ p : ℕ, p.Prime ∧ (244 - 1) * 244 < p ∧ p < 244 * 244 :=
  ⟨59333, by norm_num, by norm_num, by norm_num⟩
private theorem exists_245 : ∃ p : ℕ, p.Prime ∧ (245 - 1) * 245 < p ∧ p < 245 * 245 :=
  ⟨59791, by norm_num, by norm_num, by norm_num⟩
private theorem exists_246 : ∃ p : ℕ, p.Prime ∧ (246 - 1) * 246 < p ∧ p < 246 * 246 :=
  ⟨60271, by norm_num, by norm_num, by norm_num⟩
private theorem exists_247 : ∃ p : ℕ, p.Prime ∧ (247 - 1) * 247 < p ∧ p < 247 * 247 :=
  ⟨60763, by norm_num, by norm_num, by norm_num⟩
private theorem exists_248 : ∃ p : ℕ, p.Prime ∧ (248 - 1) * 248 < p ∧ p < 248 * 248 :=
  ⟨61261, by norm_num, by norm_num, by norm_num⟩
private theorem exists_249 : ∃ p : ℕ, p.Prime ∧ (249 - 1) * 249 < p ∧ p < 249 * 249 :=
  ⟨61757, by norm_num, by norm_num, by norm_num⟩
private theorem exists_250 : ∃ p : ℕ, p.Prime ∧ (250 - 1) * 250 < p ∧ p < 250 * 250 :=
  ⟨62273, by norm_num, by norm_num, by norm_num⟩
private theorem exists_251 : ∃ p : ℕ, p.Prime ∧ (251 - 1) * 251 < p ∧ p < 251 * 251 :=
  ⟨62753, by norm_num, by norm_num, by norm_num⟩
private theorem exists_252 : ∃ p : ℕ, p.Prime ∧ (252 - 1) * 252 < p ∧ p < 252 * 252 :=
  ⟨63277, by norm_num, by norm_num, by norm_num⟩
private theorem exists_253 : ∃ p : ℕ, p.Prime ∧ (253 - 1) * 253 < p ∧ p < 253 * 253 :=
  ⟨63761, by norm_num, by norm_num, by norm_num⟩
private theorem exists_254 : ∃ p : ℕ, p.Prime ∧ (254 - 1) * 254 < p ∧ p < 254 * 254 :=
  ⟨64271, by norm_num, by norm_num, by norm_num⟩
private theorem exists_255 : ∃ p : ℕ, p.Prime ∧ (255 - 1) * 255 < p ∧ p < 255 * 255 :=
  ⟨64781, by norm_num, by norm_num, by norm_num⟩
private theorem exists_256 : ∃ p : ℕ, p.Prime ∧ (256 - 1) * 256 < p ∧ p < 256 * 256 :=
  ⟨65287, by norm_num, by norm_num, by norm_num⟩
private theorem exists_257 : ∃ p : ℕ, p.Prime ∧ (257 - 1) * 257 < p ∧ p < 257 * 257 :=
  ⟨65809, by norm_num, by norm_num, by norm_num⟩
private theorem exists_258 : ∃ p : ℕ, p.Prime ∧ (258 - 1) * 258 < p ∧ p < 258 * 258 :=
  ⟨66337, by norm_num, by norm_num, by norm_num⟩
private theorem exists_259 : ∃ p : ℕ, p.Prime ∧ (259 - 1) * 259 < p ∧ p < 259 * 259 :=
  ⟨66841, by norm_num, by norm_num, by norm_num⟩
private theorem exists_260 : ∃ p : ℕ, p.Prime ∧ (260 - 1) * 260 < p ∧ p < 260 * 260 :=
  ⟨67343, by norm_num, by norm_num, by norm_num⟩
private theorem exists_261 : ∃ p : ℕ, p.Prime ∧ (261 - 1) * 261 < p ∧ p < 261 * 261 :=
  ⟨67867, by norm_num, by norm_num, by norm_num⟩
private theorem exists_262 : ∃ p : ℕ, p.Prime ∧ (262 - 1) * 262 < p ∧ p < 262 * 262 :=
  ⟨68389, by norm_num, by norm_num, by norm_num⟩
private theorem exists_263 : ∃ p : ℕ, p.Prime ∧ (263 - 1) * 263 < p ∧ p < 263 * 263 :=
  ⟨68909, by norm_num, by norm_num, by norm_num⟩
private theorem exists_264 : ∃ p : ℕ, p.Prime ∧ (264 - 1) * 264 < p ∧ p < 264 * 264 :=
  ⟨69439, by norm_num, by norm_num, by norm_num⟩
private theorem exists_265 : ∃ p : ℕ, p.Prime ∧ (265 - 1) * 265 < p ∧ p < 265 * 265 :=
  ⟨69991, by norm_num, by norm_num, by norm_num⟩
private theorem exists_266 : ∃ p : ℕ, p.Prime ∧ (266 - 1) * 266 < p ∧ p < 266 * 266 :=
  ⟨70501, by norm_num, by norm_num, by norm_num⟩
private theorem exists_267 : ∃ p : ℕ, p.Prime ∧ (267 - 1) * 267 < p ∧ p < 267 * 267 :=
  ⟨71023, by norm_num, by norm_num, by norm_num⟩
private theorem exists_268 : ∃ p : ℕ, p.Prime ∧ (268 - 1) * 268 < p ∧ p < 268 * 268 :=
  ⟨71563, by norm_num, by norm_num, by norm_num⟩
private theorem exists_269 : ∃ p : ℕ, p.Prime ∧ (269 - 1) * 269 < p ∧ p < 269 * 269 :=
  ⟨72101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_270 : ∃ p : ℕ, p.Prime ∧ (270 - 1) * 270 < p ∧ p < 270 * 270 :=
  ⟨72643, by norm_num, by norm_num, by norm_num⟩
private theorem exists_271 : ∃ p : ℕ, p.Prime ∧ (271 - 1) * 271 < p ∧ p < 271 * 271 :=
  ⟨73181, by norm_num, by norm_num, by norm_num⟩
private theorem exists_272 : ∃ p : ℕ, p.Prime ∧ (272 - 1) * 272 < p ∧ p < 272 * 272 :=
  ⟨73721, by norm_num, by norm_num, by norm_num⟩
private theorem exists_273 : ∃ p : ℕ, p.Prime ∧ (273 - 1) * 273 < p ∧ p < 273 * 273 :=
  ⟨74257, by norm_num, by norm_num, by norm_num⟩
private theorem exists_274 : ∃ p : ℕ, p.Prime ∧ (274 - 1) * 274 < p ∧ p < 274 * 274 :=
  ⟨74821, by norm_num, by norm_num, by norm_num⟩
private theorem exists_275 : ∃ p : ℕ, p.Prime ∧ (275 - 1) * 275 < p ∧ p < 275 * 275 :=
  ⟨75353, by norm_num, by norm_num, by norm_num⟩
private theorem exists_276 : ∃ p : ℕ, p.Prime ∧ (276 - 1) * 276 < p ∧ p < 276 * 276 :=
  ⟨75913, by norm_num, by norm_num, by norm_num⟩
private theorem exists_277 : ∃ p : ℕ, p.Prime ∧ (277 - 1) * 277 < p ∧ p < 277 * 277 :=
  ⟨76463, by norm_num, by norm_num, by norm_num⟩
private theorem exists_278 : ∃ p : ℕ, p.Prime ∧ (278 - 1) * 278 < p ∧ p < 278 * 278 :=
  ⟨77017, by norm_num, by norm_num, by norm_num⟩
private theorem exists_279 : ∃ p : ℕ, p.Prime ∧ (279 - 1) * 279 < p ∧ p < 279 * 279 :=
  ⟨77563, by norm_num, by norm_num, by norm_num⟩
private theorem exists_280 : ∃ p : ℕ, p.Prime ∧ (280 - 1) * 280 < p ∧ p < 280 * 280 :=
  ⟨78121, by norm_num, by norm_num, by norm_num⟩
private theorem exists_281 : ∃ p : ℕ, p.Prime ∧ (281 - 1) * 281 < p ∧ p < 281 * 281 :=
  ⟨78691, by norm_num, by norm_num, by norm_num⟩
private theorem exists_282 : ∃ p : ℕ, p.Prime ∧ (282 - 1) * 282 < p ∧ p < 282 * 282 :=
  ⟨79259, by norm_num, by norm_num, by norm_num⟩
private theorem exists_283 : ∃ p : ℕ, p.Prime ∧ (283 - 1) * 283 < p ∧ p < 283 * 283 :=
  ⟨79811, by norm_num, by norm_num, by norm_num⟩
private theorem exists_284 : ∃ p : ℕ, p.Prime ∧ (284 - 1) * 284 < p ∧ p < 284 * 284 :=
  ⟨80387, by norm_num, by norm_num, by norm_num⟩
private theorem exists_285 : ∃ p : ℕ, p.Prime ∧ (285 - 1) * 285 < p ∧ p < 285 * 285 :=
  ⟨80953, by norm_num, by norm_num, by norm_num⟩
private theorem exists_286 : ∃ p : ℕ, p.Prime ∧ (286 - 1) * 286 < p ∧ p < 286 * 286 :=
  ⟨81517, by norm_num, by norm_num, by norm_num⟩
private theorem exists_287 : ∃ p : ℕ, p.Prime ∧ (287 - 1) * 287 < p ∧ p < 287 * 287 :=
  ⟨82129, by norm_num, by norm_num, by norm_num⟩
private theorem exists_288 : ∃ p : ℕ, p.Prime ∧ (288 - 1) * 288 < p ∧ p < 288 * 288 :=
  ⟨82657, by norm_num, by norm_num, by norm_num⟩
private theorem exists_289 : ∃ p : ℕ, p.Prime ∧ (289 - 1) * 289 < p ∧ p < 289 * 289 :=
  ⟨83233, by norm_num, by norm_num, by norm_num⟩
private theorem exists_290 : ∃ p : ℕ, p.Prime ∧ (290 - 1) * 290 < p ∧ p < 290 * 290 :=
  ⟨83813, by norm_num, by norm_num, by norm_num⟩
private theorem exists_291 : ∃ p : ℕ, p.Prime ∧ (291 - 1) * 291 < p ∧ p < 291 * 291 :=
  ⟨84391, by norm_num, by norm_num, by norm_num⟩
private theorem exists_292 : ∃ p : ℕ, p.Prime ∧ (292 - 1) * 292 < p ∧ p < 292 * 292 :=
  ⟨84977, by norm_num, by norm_num, by norm_num⟩
private theorem exists_293 : ∃ p : ℕ, p.Prime ∧ (293 - 1) * 293 < p ∧ p < 293 * 293 :=
  ⟨85571, by norm_num, by norm_num, by norm_num⟩
private theorem exists_294 : ∃ p : ℕ, p.Prime ∧ (294 - 1) * 294 < p ∧ p < 294 * 294 :=
  ⟨86143, by norm_num, by norm_num, by norm_num⟩
private theorem exists_295 : ∃ p : ℕ, p.Prime ∧ (295 - 1) * 295 < p ∧ p < 295 * 295 :=
  ⟨86743, by norm_num, by norm_num, by norm_num⟩
private theorem exists_296 : ∃ p : ℕ, p.Prime ∧ (296 - 1) * 296 < p ∧ p < 296 * 296 :=
  ⟨87323, by norm_num, by norm_num, by norm_num⟩
private theorem exists_297 : ∃ p : ℕ, p.Prime ∧ (297 - 1) * 297 < p ∧ p < 297 * 297 :=
  ⟨87917, by norm_num, by norm_num, by norm_num⟩
private theorem exists_298 : ∃ p : ℕ, p.Prime ∧ (298 - 1) * 298 < p ∧ p < 298 * 298 :=
  ⟨88513, by norm_num, by norm_num, by norm_num⟩
private theorem exists_299 : ∃ p : ℕ, p.Prime ∧ (299 - 1) * 299 < p ∧ p < 299 * 299 :=
  ⟨89107, by norm_num, by norm_num, by norm_num⟩
private theorem exists_300 : ∃ p : ℕ, p.Prime ∧ (300 - 1) * 300 < p ∧ p < 300 * 300 :=
  ⟨89753, by norm_num, by norm_num, by norm_num⟩
private theorem exists_301 : ∃ p : ℕ, p.Prime ∧ (301 - 1) * 301 < p ∧ p < 301 * 301 :=
  ⟨90313, by norm_num, by norm_num, by norm_num⟩
private theorem exists_302 : ∃ p : ℕ, p.Prime ∧ (302 - 1) * 302 < p ∧ p < 302 * 302 :=
  ⟨90907, by norm_num, by norm_num, by norm_num⟩
private theorem exists_303 : ∃ p : ℕ, p.Prime ∧ (303 - 1) * 303 < p ∧ p < 303 * 303 :=
  ⟨91513, by norm_num, by norm_num, by norm_num⟩
private theorem exists_304 : ∃ p : ℕ, p.Prime ∧ (304 - 1) * 304 < p ∧ p < 304 * 304 :=
  ⟨92119, by norm_num, by norm_num, by norm_num⟩
private theorem exists_305 : ∃ p : ℕ, p.Prime ∧ (305 - 1) * 305 < p ∧ p < 305 * 305 :=
  ⟨92723, by norm_num, by norm_num, by norm_num⟩
private theorem exists_306 : ∃ p : ℕ, p.Prime ∧ (306 - 1) * 306 < p ∧ p < 306 * 306 :=
  ⟨93337, by norm_num, by norm_num, by norm_num⟩
private theorem exists_307 : ∃ p : ℕ, p.Prime ∧ (307 - 1) * 307 < p ∧ p < 307 * 307 :=
  ⟨93949, by norm_num, by norm_num, by norm_num⟩
private theorem exists_308 : ∃ p : ℕ, p.Prime ∧ (308 - 1) * 308 < p ∧ p < 308 * 308 :=
  ⟨94559, by norm_num, by norm_num, by norm_num⟩
private theorem exists_309 : ∃ p : ℕ, p.Prime ∧ (309 - 1) * 309 < p ∧ p < 309 * 309 :=
  ⟨95177, by norm_num, by norm_num, by norm_num⟩
private theorem exists_310 : ∃ p : ℕ, p.Prime ∧ (310 - 1) * 310 < p ∧ p < 310 * 310 :=
  ⟨95791, by norm_num, by norm_num, by norm_num⟩
private theorem exists_311 : ∃ p : ℕ, p.Prime ∧ (311 - 1) * 311 < p ∧ p < 311 * 311 :=
  ⟨96419, by norm_num, by norm_num, by norm_num⟩
private theorem exists_312 : ∃ p : ℕ, p.Prime ∧ (312 - 1) * 312 < p ∧ p < 312 * 312 :=
  ⟨97039, by norm_num, by norm_num, by norm_num⟩
private theorem exists_313 : ∃ p : ℕ, p.Prime ∧ (313 - 1) * 313 < p ∧ p < 313 * 313 :=
  ⟨97673, by norm_num, by norm_num, by norm_num⟩
private theorem exists_314 : ∃ p : ℕ, p.Prime ∧ (314 - 1) * 314 < p ∧ p < 314 * 314 :=
  ⟨98297, by norm_num, by norm_num, by norm_num⟩
private theorem exists_315 : ∃ p : ℕ, p.Prime ∧ (315 - 1) * 315 < p ∧ p < 315 * 315 :=
  ⟨98911, by norm_num, by norm_num, by norm_num⟩
private theorem exists_316 : ∃ p : ℕ, p.Prime ∧ (316 - 1) * 316 < p ∧ p < 316 * 316 :=
  ⟨99551, by norm_num, by norm_num, by norm_num⟩
private theorem exists_317 : ∃ p : ℕ, p.Prime ∧ (317 - 1) * 317 < p ∧ p < 317 * 317 :=
  ⟨100183, by norm_num, by norm_num, by norm_num⟩
private theorem exists_318 : ∃ p : ℕ, p.Prime ∧ (318 - 1) * 318 < p ∧ p < 318 * 318 :=
  ⟨100811, by norm_num, by norm_num, by norm_num⟩
private theorem exists_319 : ∃ p : ℕ, p.Prime ∧ (319 - 1) * 319 < p ∧ p < 319 * 319 :=
  ⟨101449, by norm_num, by norm_num, by norm_num⟩
private theorem exists_320 : ∃ p : ℕ, p.Prime ∧ (320 - 1) * 320 < p ∧ p < 320 * 320 :=
  ⟨102101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_321 : ∃ p : ℕ, p.Prime ∧ (321 - 1) * 321 < p ∧ p < 321 * 321 :=
  ⟨102761, by norm_num, by norm_num, by norm_num⟩
private theorem exists_322 : ∃ p : ℕ, p.Prime ∧ (322 - 1) * 322 < p ∧ p < 322 * 322 :=
  ⟨103387, by norm_num, by norm_num, by norm_num⟩
private theorem exists_323 : ∃ p : ℕ, p.Prime ∧ (323 - 1) * 323 < p ∧ p < 323 * 323 :=
  ⟨104009, by norm_num, by norm_num, by norm_num⟩
private theorem exists_324 : ∃ p : ℕ, p.Prime ∧ (324 - 1) * 324 < p ∧ p < 324 * 324 :=
  ⟨104659, by norm_num, by norm_num, by norm_num⟩
private theorem exists_325 : ∃ p : ℕ, p.Prime ∧ (325 - 1) * 325 < p ∧ p < 325 * 325 :=
  ⟨105319, by norm_num, by norm_num, by norm_num⟩
private theorem exists_326 : ∃ p : ℕ, p.Prime ∧ (326 - 1) * 326 < p ∧ p < 326 * 326 :=
  ⟨105953, by norm_num, by norm_num, by norm_num⟩
private theorem exists_327 : ∃ p : ℕ, p.Prime ∧ (327 - 1) * 327 < p ∧ p < 327 * 327 :=
  ⟨106619, by norm_num, by norm_num, by norm_num⟩
private theorem exists_328 : ∃ p : ℕ, p.Prime ∧ (328 - 1) * 328 < p ∧ p < 328 * 328 :=
  ⟨107269, by norm_num, by norm_num, by norm_num⟩
private theorem exists_329 : ∃ p : ℕ, p.Prime ∧ (329 - 1) * 329 < p ∧ p < 329 * 329 :=
  ⟨107923, by norm_num, by norm_num, by norm_num⟩
private theorem exists_330 : ∃ p : ℕ, p.Prime ∧ (330 - 1) * 330 < p ∧ p < 330 * 330 :=
  ⟨108571, by norm_num, by norm_num, by norm_num⟩
private theorem exists_331 : ∃ p : ℕ, p.Prime ∧ (331 - 1) * 331 < p ∧ p < 331 * 331 :=
  ⟨109253, by norm_num, by norm_num, by norm_num⟩
private theorem exists_332 : ∃ p : ℕ, p.Prime ∧ (332 - 1) * 332 < p ∧ p < 332 * 332 :=
  ⟨109897, by norm_num, by norm_num, by norm_num⟩
private theorem exists_333 : ∃ p : ℕ, p.Prime ∧ (333 - 1) * 333 < p ∧ p < 333 * 333 :=
  ⟨110557, by norm_num, by norm_num, by norm_num⟩
private theorem exists_334 : ∃ p : ℕ, p.Prime ∧ (334 - 1) * 334 < p ∧ p < 334 * 334 :=
  ⟨111227, by norm_num, by norm_num, by norm_num⟩
private theorem exists_335 : ∃ p : ℕ, p.Prime ∧ (335 - 1) * 335 < p ∧ p < 335 * 335 :=
  ⟨111893, by norm_num, by norm_num, by norm_num⟩
private theorem exists_336 : ∃ p : ℕ, p.Prime ∧ (336 - 1) * 336 < p ∧ p < 336 * 336 :=
  ⟨112571, by norm_num, by norm_num, by norm_num⟩
private theorem exists_337 : ∃ p : ℕ, p.Prime ∧ (337 - 1) * 337 < p ∧ p < 337 * 337 :=
  ⟨113233, by norm_num, by norm_num, by norm_num⟩
private theorem exists_338 : ∃ p : ℕ, p.Prime ∧ (338 - 1) * 338 < p ∧ p < 338 * 338 :=
  ⟨113909, by norm_num, by norm_num, by norm_num⟩
private theorem exists_339 : ∃ p : ℕ, p.Prime ∧ (339 - 1) * 339 < p ∧ p < 339 * 339 :=
  ⟨114593, by norm_num, by norm_num, by norm_num⟩
private theorem exists_340 : ∃ p : ℕ, p.Prime ∧ (340 - 1) * 340 < p ∧ p < 340 * 340 :=
  ⟨115279, by norm_num, by norm_num, by norm_num⟩
private theorem exists_341 : ∃ p : ℕ, p.Prime ∧ (341 - 1) * 341 < p ∧ p < 341 * 341 :=
  ⟨115963, by norm_num, by norm_num, by norm_num⟩
private theorem exists_342 : ∃ p : ℕ, p.Prime ∧ (342 - 1) * 342 < p ∧ p < 342 * 342 :=
  ⟨116639, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343 : ∃ p : ℕ, p.Prime ∧ (343 - 1) * 343 < p ∧ p < 343 * 343 :=
  ⟨117307, by norm_num, by norm_num, by norm_num⟩
private theorem exists_344 : ∃ p : ℕ, p.Prime ∧ (344 - 1) * 344 < p ∧ p < 344 * 344 :=
  ⟨118033, by norm_num, by norm_num, by norm_num⟩
private theorem exists_345 : ∃ p : ℕ, p.Prime ∧ (345 - 1) * 345 < p ∧ p < 345 * 345 :=
  ⟨118681, by norm_num, by norm_num, by norm_num⟩
private theorem exists_346 : ∃ p : ℕ, p.Prime ∧ (346 - 1) * 346 < p ∧ p < 346 * 346 :=
  ⟨119389, by norm_num, by norm_num, by norm_num⟩
private theorem exists_347 : ∃ p : ℕ, p.Prime ∧ (347 - 1) * 347 < p ∧ p < 347 * 347 :=
  ⟨120067, by norm_num, by norm_num, by norm_num⟩
private theorem exists_348 : ∃ p : ℕ, p.Prime ∧ (348 - 1) * 348 < p ∧ p < 348 * 348 :=
  ⟨120763, by norm_num, by norm_num, by norm_num⟩
private theorem exists_349 : ∃ p : ℕ, p.Prime ∧ (349 - 1) * 349 < p ∧ p < 349 * 349 :=
  ⟨121453, by norm_num, by norm_num, by norm_num⟩
private theorem exists_350 : ∃ p : ℕ, p.Prime ∧ (350 - 1) * 350 < p ∧ p < 350 * 350 :=
  ⟨122167, by norm_num, by norm_num, by norm_num⟩
private theorem exists_351 : ∃ p : ℕ, p.Prime ∧ (351 - 1) * 351 < p ∧ p < 351 * 351 :=
  ⟨122861, by norm_num, by norm_num, by norm_num⟩
private theorem exists_352 : ∃ p : ℕ, p.Prime ∧ (352 - 1) * 352 < p ∧ p < 352 * 352 :=
  ⟨123553, by norm_num, by norm_num, by norm_num⟩
private theorem exists_353 : ∃ p : ℕ, p.Prime ∧ (353 - 1) * 353 < p ∧ p < 353 * 353 :=
  ⟨124277, by norm_num, by norm_num, by norm_num⟩
private theorem exists_354 : ∃ p : ℕ, p.Prime ∧ (354 - 1) * 354 < p ∧ p < 354 * 354 :=
  ⟨124979, by norm_num, by norm_num, by norm_num⟩
private theorem exists_355 : ∃ p : ℕ, p.Prime ∧ (355 - 1) * 355 < p ∧ p < 355 * 355 :=
  ⟨125683, by norm_num, by norm_num, by norm_num⟩
private theorem exists_356 : ∃ p : ℕ, p.Prime ∧ (356 - 1) * 356 < p ∧ p < 356 * 356 :=
  ⟨126397, by norm_num, by norm_num, by norm_num⟩
private theorem exists_357 : ∃ p : ℕ, p.Prime ∧ (357 - 1) * 357 < p ∧ p < 357 * 357 :=
  ⟨127103, by norm_num, by norm_num, by norm_num⟩
private theorem exists_358 : ∃ p : ℕ, p.Prime ∧ (358 - 1) * 358 < p ∧ p < 358 * 358 :=
  ⟨127807, by norm_num, by norm_num, by norm_num⟩
private theorem exists_359 : ∃ p : ℕ, p.Prime ∧ (359 - 1) * 359 < p ∧ p < 359 * 359 :=
  ⟨128549, by norm_num, by norm_num, by norm_num⟩
private theorem exists_360 : ∃ p : ℕ, p.Prime ∧ (360 - 1) * 360 < p ∧ p < 360 * 360 :=
  ⟨129263, by norm_num, by norm_num, by norm_num⟩
private theorem exists_361 : ∃ p : ℕ, p.Prime ∧ (361 - 1) * 361 < p ∧ p < 361 * 361 :=
  ⟨129967, by norm_num, by norm_num, by norm_num⟩
private theorem exists_362 : ∃ p : ℕ, p.Prime ∧ (362 - 1) * 362 < p ∧ p < 362 * 362 :=
  ⟨130687, by norm_num, by norm_num, by norm_num⟩
private theorem exists_363 : ∃ p : ℕ, p.Prime ∧ (363 - 1) * 363 < p ∧ p < 363 * 363 :=
  ⟨131413, by norm_num, by norm_num, by norm_num⟩
private theorem exists_364 : ∃ p : ℕ, p.Prime ∧ (364 - 1) * 364 < p ∧ p < 364 * 364 :=
  ⟨132137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_365 : ∃ p : ℕ, p.Prime ∧ (365 - 1) * 365 < p ∧ p < 365 * 365 :=
  ⟨132863, by norm_num, by norm_num, by norm_num⟩
private theorem exists_366 : ∃ p : ℕ, p.Prime ∧ (366 - 1) * 366 < p ∧ p < 366 * 366 :=
  ⟨133597, by norm_num, by norm_num, by norm_num⟩
private theorem exists_367 : ∃ p : ℕ, p.Prime ∧ (367 - 1) * 367 < p ∧ p < 367 * 367 :=
  ⟨134327, by norm_num, by norm_num, by norm_num⟩
private theorem exists_368 : ∃ p : ℕ, p.Prime ∧ (368 - 1) * 368 < p ∧ p < 368 * 368 :=
  ⟨135059, by norm_num, by norm_num, by norm_num⟩
private theorem exists_369 : ∃ p : ℕ, p.Prime ∧ (369 - 1) * 369 < p ∧ p < 369 * 369 :=
  ⟨135799, by norm_num, by norm_num, by norm_num⟩
private theorem exists_370 : ∃ p : ℕ, p.Prime ∧ (370 - 1) * 370 < p ∧ p < 370 * 370 :=
  ⟨136531, by norm_num, by norm_num, by norm_num⟩
private theorem exists_371 : ∃ p : ℕ, p.Prime ∧ (371 - 1) * 371 < p ∧ p < 371 * 371 :=
  ⟨137273, by norm_num, by norm_num, by norm_num⟩
private theorem exists_372 : ∃ p : ℕ, p.Prime ∧ (372 - 1) * 372 < p ∧ p < 372 * 372 :=
  ⟨138041, by norm_num, by norm_num, by norm_num⟩
private theorem exists_373 : ∃ p : ℕ, p.Prime ∧ (373 - 1) * 373 < p ∧ p < 373 * 373 :=
  ⟨138763, by norm_num, by norm_num, by norm_num⟩
private theorem exists_374 : ∃ p : ℕ, p.Prime ∧ (374 - 1) * 374 < p ∧ p < 374 * 374 :=
  ⟨139511, by norm_num, by norm_num, by norm_num⟩
private theorem exists_375 : ∃ p : ℕ, p.Prime ∧ (375 - 1) * 375 < p ∧ p < 375 * 375 :=
  ⟨140263, by norm_num, by norm_num, by norm_num⟩
private theorem exists_376 : ∃ p : ℕ, p.Prime ∧ (376 - 1) * 376 < p ∧ p < 376 * 376 :=
  ⟨141023, by norm_num, by norm_num, by norm_num⟩
private theorem exists_377 : ∃ p : ℕ, p.Prime ∧ (377 - 1) * 377 < p ∧ p < 377 * 377 :=
  ⟨141761, by norm_num, by norm_num, by norm_num⟩
private theorem exists_378 : ∃ p : ℕ, p.Prime ∧ (378 - 1) * 378 < p ∧ p < 378 * 378 :=
  ⟨142529, by norm_num, by norm_num, by norm_num⟩
private theorem exists_379 : ∃ p : ℕ, p.Prime ∧ (379 - 1) * 379 < p ∧ p < 379 * 379 :=
  ⟨143263, by norm_num, by norm_num, by norm_num⟩
private theorem exists_380 : ∃ p : ℕ, p.Prime ∧ (380 - 1) * 380 < p ∧ p < 380 * 380 :=
  ⟨144031, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_231_250 (m : ℕ) (hlo : 231 ≤ m) (hhi : m ≤ 250) :
    ∃ p : ℕ, p.Prime ∧ (m - 1) * m < p ∧ p < m * m := by
  interval_cases m
  · exact exists_231
  · exact exists_232
  · exact exists_233
  · exact exists_234
  · exact exists_235
  · exact exists_236
  · exact exists_237
  · exact exists_238
  · exact exists_239
  · exact exists_240
  · exact exists_241
  · exact exists_242
  · exact exists_243
  · exact exists_244
  · exact exists_245
  · exact exists_246
  · exact exists_247
  · exact exists_248
  · exact exists_249
  · exact exists_250
private theorem exists_block_251_270 (m : ℕ) (hlo : 251 ≤ m) (hhi : m ≤ 270) :
    ∃ p : ℕ, p.Prime ∧ (m - 1) * m < p ∧ p < m * m := by
  interval_cases m
  · exact exists_251
  · exact exists_252
  · exact exists_253
  · exact exists_254
  · exact exists_255
  · exact exists_256
  · exact exists_257
  · exact exists_258
  · exact exists_259
  · exact exists_260
  · exact exists_261
  · exact exists_262
  · exact exists_263
  · exact exists_264
  · exact exists_265
  · exact exists_266
  · exact exists_267
  · exact exists_268
  · exact exists_269
  · exact exists_270
private theorem exists_block_271_290 (m : ℕ) (hlo : 271 ≤ m) (hhi : m ≤ 290) :
    ∃ p : ℕ, p.Prime ∧ (m - 1) * m < p ∧ p < m * m := by
  interval_cases m
  · exact exists_271
  · exact exists_272
  · exact exists_273
  · exact exists_274
  · exact exists_275
  · exact exists_276
  · exact exists_277
  · exact exists_278
  · exact exists_279
  · exact exists_280
  · exact exists_281
  · exact exists_282
  · exact exists_283
  · exact exists_284
  · exact exists_285
  · exact exists_286
  · exact exists_287
  · exact exists_288
  · exact exists_289
  · exact exists_290
private theorem exists_block_291_310 (m : ℕ) (hlo : 291 ≤ m) (hhi : m ≤ 310) :
    ∃ p : ℕ, p.Prime ∧ (m - 1) * m < p ∧ p < m * m := by
  interval_cases m
  · exact exists_291
  · exact exists_292
  · exact exists_293
  · exact exists_294
  · exact exists_295
  · exact exists_296
  · exact exists_297
  · exact exists_298
  · exact exists_299
  · exact exists_300
  · exact exists_301
  · exact exists_302
  · exact exists_303
  · exact exists_304
  · exact exists_305
  · exact exists_306
  · exact exists_307
  · exact exists_308
  · exact exists_309
  · exact exists_310
private theorem exists_block_311_330 (m : ℕ) (hlo : 311 ≤ m) (hhi : m ≤ 330) :
    ∃ p : ℕ, p.Prime ∧ (m - 1) * m < p ∧ p < m * m := by
  interval_cases m
  · exact exists_311
  · exact exists_312
  · exact exists_313
  · exact exists_314
  · exact exists_315
  · exact exists_316
  · exact exists_317
  · exact exists_318
  · exact exists_319
  · exact exists_320
  · exact exists_321
  · exact exists_322
  · exact exists_323
  · exact exists_324
  · exact exists_325
  · exact exists_326
  · exact exists_327
  · exact exists_328
  · exact exists_329
  · exact exists_330
private theorem exists_block_331_350 (m : ℕ) (hlo : 331 ≤ m) (hhi : m ≤ 350) :
    ∃ p : ℕ, p.Prime ∧ (m - 1) * m < p ∧ p < m * m := by
  interval_cases m
  · exact exists_331
  · exact exists_332
  · exact exists_333
  · exact exists_334
  · exact exists_335
  · exact exists_336
  · exact exists_337
  · exact exists_338
  · exact exists_339
  · exact exists_340
  · exact exists_341
  · exact exists_342
  · exact exists_343
  · exact exists_344
  · exact exists_345
  · exact exists_346
  · exact exists_347
  · exact exists_348
  · exact exists_349
  · exact exists_350
private theorem exists_block_351_370 (m : ℕ) (hlo : 351 ≤ m) (hhi : m ≤ 370) :
    ∃ p : ℕ, p.Prime ∧ (m - 1) * m < p ∧ p < m * m := by
  interval_cases m
  · exact exists_351
  · exact exists_352
  · exact exists_353
  · exact exists_354
  · exact exists_355
  · exact exists_356
  · exact exists_357
  · exact exists_358
  · exact exists_359
  · exact exists_360
  · exact exists_361
  · exact exists_362
  · exact exists_363
  · exact exists_364
  · exact exists_365
  · exact exists_366
  · exact exists_367
  · exact exists_368
  · exact exists_369
  · exact exists_370
private theorem exists_block_371_380 (m : ℕ) (hlo : 371 ≤ m) (hhi : m ≤ 380) :
    ∃ p : ℕ, p.Prime ∧ (m - 1) * m < p ∧ p < m * m := by
  interval_cases m
  · exact exists_371
  · exact exists_372
  · exact exists_373
  · exact exists_374
  · exact exists_375
  · exact exists_376
  · exact exists_377
  · exact exists_378
  · exact exists_379
  · exact exists_380

private theorem exists_of_range (m : ℕ) (hlo : 231 ≤ m) (hN : m ≤ 380) :
    ∃ p : ℕ, p.Prime ∧ (m - 1) * m < p ∧ p < m * m := by
  rcases Nat.lt_or_ge m 251 with h251 | h251
  · exact exists_block_231_250 m hlo (Nat.lt_succ_iff.mp h251)
  rcases Nat.lt_or_ge m 271 with h271 | h271
  · exact exists_block_251_270 m h251 (Nat.lt_succ_iff.mp h271)
  rcases Nat.lt_or_ge m 291 with h291 | h291
  · exact exists_block_271_290 m h271 (Nat.lt_succ_iff.mp h291)
  rcases Nat.lt_or_ge m 311 with h311 | h311
  · exact exists_block_291_310 m h291 (Nat.lt_succ_iff.mp h311)
  rcases Nat.lt_or_ge m 331 with h331 | h331
  · exact exists_block_311_330 m h311 (Nat.lt_succ_iff.mp h331)
  rcases Nat.lt_or_ge m 351 with h351 | h351
  · exact exists_block_331_350 m h331 (Nat.lt_succ_iff.mp h351)
  rcases Nat.lt_or_ge m 371 with h371 | h371
  · exact exists_block_351_370 m h351 (Nat.lt_succ_iff.mp h371)
  exact exists_block_371_380 m h371 hN

def H1 : Prop :=
  ∀ m : ℕ, 230 < m → m ≤ 380 → ∃ p : ℕ, p.Prime ∧ (m - 1) * m < p ∧ p < m * m

def H2 : Prop :=
  ∀ m : ℕ, 380 < m → ∃ p : ℕ, p.Prime ∧ (m - 1) * m < p ∧ p < m * m

theorem H1_holds : H1 := by
  intro m hm hN
  exact exists_of_range m (by omega) hN

theorem main : H1 → H2 → OMA.R_oeis_a083382_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 m hl
  rcases Nat.lt_or_ge 380 m with h | h
  · exact h2 m h
  · exact h1 m hl h

end OMA.R_oeis_a083382_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
