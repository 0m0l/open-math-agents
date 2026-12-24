import OMAReductions.R_oeis_a072341_R1_H2_R1_H2_R1
import Mathlib

/-
  Every n with 230 < n ≤ 380 satisfies the leftover claim H2 of oeis-a072341.R1.H2.R1.H2.R1, by explicit witnesses.
  The leftover is every n > 380.
-/

namespace OMA.R_oeis_a072341_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a072341

private theorem exists_231 (_h1 : 1 ≤ 231) :
    ∃ k : ℕ, k ≤ 231 ∧ Nat.Prime (k * sigma 231 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 231 = 384 := by decide
  rw [hs]
  norm_num
private theorem exists_232 (_h1 : 1 ≤ 232) :
    ∃ k : ℕ, k ≤ 232 ∧ Nat.Prime (k * sigma 232 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  have hs : sigma 232 = 450 := by decide
  rw [hs]
  norm_num
private theorem exists_233 (_h1 : 1 ≤ 233) :
    ∃ k : ℕ, k ≤ 233 ∧ Nat.Prime (k * sigma 233 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  have hs : sigma 233 = 234 := by decide
  rw [hs]
  norm_num
private theorem exists_234 (_h1 : 1 ≤ 234) :
    ∃ k : ℕ, k ≤ 234 ∧ Nat.Prime (k * sigma 234 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 234 = 546 := by decide
  rw [hs]
  norm_num
private theorem exists_235 (_h1 : 1 ≤ 235) :
    ∃ k : ℕ, k ≤ 235 ∧ Nat.Prime (k * sigma 235 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 235 = 288 := by decide
  rw [hs]
  norm_num
private theorem exists_236 (_h1 : 1 ≤ 236) :
    ∃ k : ℕ, k ≤ 236 ∧ Nat.Prime (k * sigma 236 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 236 = 420 := by decide
  rw [hs]
  norm_num
private theorem exists_237 (_h1 : 1 ≤ 237) :
    ∃ k : ℕ, k ≤ 237 ∧ Nat.Prime (k * sigma 237 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 237 = 320 := by decide
  rw [hs]
  norm_num
private theorem exists_238 (_h1 : 1 ≤ 238) :
    ∃ k : ℕ, k ≤ 238 ∧ Nat.Prime (k * sigma 238 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 238 = 432 := by decide
  rw [hs]
  norm_num
private theorem exists_239 (_h1 : 1 ≤ 239) :
    ∃ k : ℕ, k ≤ 239 ∧ Nat.Prime (k * sigma 239 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 239 = 240 := by decide
  rw [hs]
  norm_num
private theorem exists_240 (_h1 : 1 ≤ 240) :
    ∃ k : ℕ, k ≤ 240 ∧ Nat.Prime (k * sigma 240 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 240 = 744 := by decide
  rw [hs]
  norm_num
private theorem exists_241 (_h1 : 1 ≤ 241) :
    ∃ k : ℕ, k ≤ 241 ∧ Nat.Prime (k * sigma 241 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 241 = 242 := by decide
  rw [hs]
  norm_num
private theorem exists_242 (_h1 : 1 ≤ 242) :
    ∃ k : ℕ, k ≤ 242 ∧ Nat.Prime (k * sigma 242 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  have hs : sigma 242 = 399 := by decide
  rw [hs]
  norm_num
private theorem exists_243 (_h1 : 1 ≤ 243) :
    ∃ k : ℕ, k ≤ 243 ∧ Nat.Prime (k * sigma 243 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 243 = 364 := by decide
  rw [hs]
  norm_num
private theorem exists_244 (_h1 : 1 ≤ 244) :
    ∃ k : ℕ, k ≤ 244 ∧ Nat.Prime (k * sigma 244 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 244 = 434 := by decide
  rw [hs]
  norm_num
private theorem exists_245 (_h1 : 1 ≤ 245) :
    ∃ k : ℕ, k ≤ 245 ∧ Nat.Prime (k * sigma 245 + 1) := by
  refine ⟨6, by norm_num, ?_⟩
  have hs : sigma 245 = 342 := by decide
  rw [hs]
  norm_num
private theorem exists_246 (_h1 : 1 ≤ 246) :
    ∃ k : ℕ, k ≤ 246 ∧ Nat.Prime (k * sigma 246 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 246 = 504 := by decide
  rw [hs]
  norm_num
private theorem exists_247 (_h1 : 1 ≤ 247) :
    ∃ k : ℕ, k ≤ 247 ∧ Nat.Prime (k * sigma 247 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 247 = 280 := by decide
  rw [hs]
  norm_num
private theorem exists_248 (_h1 : 1 ≤ 248) :
    ∃ k : ℕ, k ≤ 248 ∧ Nat.Prime (k * sigma 248 + 1) := by
  refine ⟨7, by norm_num, ?_⟩
  have hs : sigma 248 = 480 := by decide
  rw [hs]
  norm_num
private theorem exists_249 (_h1 : 1 ≤ 249) :
    ∃ k : ℕ, k ≤ 249 ∧ Nat.Prime (k * sigma 249 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 249 = 336 := by decide
  rw [hs]
  norm_num
private theorem exists_250 (_h1 : 1 ≤ 250) :
    ∃ k : ℕ, k ≤ 250 ∧ Nat.Prime (k * sigma 250 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 250 = 468 := by decide
  rw [hs]
  norm_num
private theorem exists_251 (_h1 : 1 ≤ 251) :
    ∃ k : ℕ, k ≤ 251 ∧ Nat.Prime (k * sigma 251 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 251 = 252 := by decide
  rw [hs]
  norm_num
private theorem exists_252 (_h1 : 1 ≤ 252) :
    ∃ k : ℕ, k ≤ 252 ∧ Nat.Prime (k * sigma 252 + 1) := by
  refine ⟨9, by norm_num, ?_⟩
  have hs : sigma 252 = 728 := by decide
  rw [hs]
  norm_num
private theorem exists_253 (_h1 : 1 ≤ 253) :
    ∃ k : ℕ, k ≤ 253 ∧ Nat.Prime (k * sigma 253 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 253 = 288 := by decide
  rw [hs]
  norm_num
private theorem exists_254 (_h1 : 1 ≤ 254) :
    ∃ k : ℕ, k ≤ 254 ∧ Nat.Prime (k * sigma 254 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 254 = 384 := by decide
  rw [hs]
  norm_num
private theorem exists_255 (_h1 : 1 ≤ 255) :
    ∃ k : ℕ, k ≤ 255 ∧ Nat.Prime (k * sigma 255 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 255 = 432 := by decide
  rw [hs]
  norm_num
private theorem exists_256 (_h1 : 1 ≤ 256) :
    ∃ k : ℕ, k ≤ 256 ∧ Nat.Prime (k * sigma 256 + 1) := by
  refine ⟨6, by norm_num, ?_⟩
  have hs : sigma 256 = 511 := by decide
  rw [hs]
  norm_num
private theorem exists_257 (_h1 : 1 ≤ 257) :
    ∃ k : ℕ, k ≤ 257 ∧ Nat.Prime (k * sigma 257 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  have hs : sigma 257 = 258 := by decide
  rw [hs]
  norm_num
private theorem exists_258 (_h1 : 1 ≤ 258) :
    ∃ k : ℕ, k ≤ 258 ∧ Nat.Prime (k * sigma 258 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  have hs : sigma 258 = 528 := by decide
  rw [hs]
  norm_num
private theorem exists_259 (_h1 : 1 ≤ 259) :
    ∃ k : ℕ, k ≤ 259 ∧ Nat.Prime (k * sigma 259 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  have hs : sigma 259 = 304 := by decide
  rw [hs]
  norm_num
private theorem exists_260 (_h1 : 1 ≤ 260) :
    ∃ k : ℕ, k ≤ 260 ∧ Nat.Prime (k * sigma 260 + 1) := by
  refine ⟨6, by norm_num, ?_⟩
  have hs : sigma 260 = 588 := by decide
  rw [hs]
  norm_num
private theorem exists_261 (_h1 : 1 ≤ 261) :
    ∃ k : ℕ, k ≤ 261 ∧ Nat.Prime (k * sigma 261 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 261 = 390 := by decide
  rw [hs]
  norm_num
private theorem exists_262 (_h1 : 1 ≤ 262) :
    ∃ k : ℕ, k ≤ 262 ∧ Nat.Prime (k * sigma 262 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 262 = 396 := by decide
  rw [hs]
  norm_num
private theorem exists_263 (_h1 : 1 ≤ 263) :
    ∃ k : ℕ, k ≤ 263 ∧ Nat.Prime (k * sigma 263 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 263 = 264 := by decide
  rw [hs]
  norm_num
private theorem exists_264 (_h1 : 1 ≤ 264) :
    ∃ k : ℕ, k ≤ 264 ∧ Nat.Prime (k * sigma 264 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 264 = 720 := by decide
  rw [hs]
  norm_num
private theorem exists_265 (_h1 : 1 ≤ 265) :
    ∃ k : ℕ, k ≤ 265 ∧ Nat.Prime (k * sigma 265 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  have hs : sigma 265 = 324 := by decide
  rw [hs]
  norm_num
private theorem exists_266 (_h1 : 1 ≤ 266) :
    ∃ k : ℕ, k ≤ 266 ∧ Nat.Prime (k * sigma 266 + 1) := by
  refine ⟨7, by norm_num, ?_⟩
  have hs : sigma 266 = 480 := by decide
  rw [hs]
  norm_num
private theorem exists_267 (_h1 : 1 ≤ 267) :
    ∃ k : ℕ, k ≤ 267 ∧ Nat.Prime (k * sigma 267 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 267 = 360 := by decide
  rw [hs]
  norm_num
private theorem exists_268 (_h1 : 1 ≤ 268) :
    ∃ k : ℕ, k ≤ 268 ∧ Nat.Prime (k * sigma 268 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 268 = 476 := by decide
  rw [hs]
  norm_num
private theorem exists_269 (_h1 : 1 ≤ 269) :
    ∃ k : ℕ, k ≤ 269 ∧ Nat.Prime (k * sigma 269 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 269 = 270 := by decide
  rw [hs]
  norm_num
private theorem exists_270 (_h1 : 1 ≤ 270) :
    ∃ k : ℕ, k ≤ 270 ∧ Nat.Prime (k * sigma 270 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 270 = 720 := by decide
  rw [hs]
  norm_num
private theorem exists_271 (_h1 : 1 ≤ 271) :
    ∃ k : ℕ, k ≤ 271 ∧ Nat.Prime (k * sigma 271 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 271 = 272 := by decide
  rw [hs]
  norm_num
private theorem exists_272 (_h1 : 1 ≤ 272) :
    ∃ k : ℕ, k ≤ 272 ∧ Nat.Prime (k * sigma 272 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 272 = 558 := by decide
  rw [hs]
  norm_num
private theorem exists_273 (_h1 : 1 ≤ 273) :
    ∃ k : ℕ, k ≤ 273 ∧ Nat.Prime (k * sigma 273 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 273 = 448 := by decide
  rw [hs]
  norm_num
private theorem exists_274 (_h1 : 1 ≤ 274) :
    ∃ k : ℕ, k ≤ 274 ∧ Nat.Prime (k * sigma 274 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 274 = 414 := by decide
  rw [hs]
  norm_num
private theorem exists_275 (_h1 : 1 ≤ 275) :
    ∃ k : ℕ, k ≤ 275 ∧ Nat.Prime (k * sigma 275 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 275 = 372 := by decide
  rw [hs]
  norm_num
private theorem exists_276 (_h1 : 1 ≤ 276) :
    ∃ k : ℕ, k ≤ 276 ∧ Nat.Prime (k * sigma 276 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 276 = 672 := by decide
  rw [hs]
  norm_num
private theorem exists_277 (_h1 : 1 ≤ 277) :
    ∃ k : ℕ, k ≤ 277 ∧ Nat.Prime (k * sigma 277 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 277 = 278 := by decide
  rw [hs]
  norm_num
private theorem exists_278 (_h1 : 1 ≤ 278) :
    ∃ k : ℕ, k ≤ 278 ∧ Nat.Prime (k * sigma 278 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 278 = 420 := by decide
  rw [hs]
  norm_num
private theorem exists_279 (_h1 : 1 ≤ 279) :
    ∃ k : ℕ, k ≤ 279 ∧ Nat.Prime (k * sigma 279 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 279 = 416 := by decide
  rw [hs]
  norm_num
private theorem exists_280 (_h1 : 1 ≤ 280) :
    ∃ k : ℕ, k ≤ 280 ∧ Nat.Prime (k * sigma 280 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 280 = 720 := by decide
  rw [hs]
  norm_num
private theorem exists_281 (_h1 : 1 ≤ 281) :
    ∃ k : ℕ, k ≤ 281 ∧ Nat.Prime (k * sigma 281 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 281 = 282 := by decide
  rw [hs]
  norm_num
private theorem exists_282 (_h1 : 1 ≤ 282) :
    ∃ k : ℕ, k ≤ 282 ∧ Nat.Prime (k * sigma 282 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 282 = 576 := by decide
  rw [hs]
  norm_num
private theorem exists_283 (_h1 : 1 ≤ 283) :
    ∃ k : ℕ, k ≤ 283 ∧ Nat.Prime (k * sigma 283 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 283 = 284 := by decide
  rw [hs]
  norm_num
private theorem exists_284 (_h1 : 1 ≤ 284) :
    ∃ k : ℕ, k ≤ 284 ∧ Nat.Prime (k * sigma 284 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 284 = 504 := by decide
  rw [hs]
  norm_num
private theorem exists_285 (_h1 : 1 ≤ 285) :
    ∃ k : ℕ, k ≤ 285 ∧ Nat.Prime (k * sigma 285 + 1) := by
  refine ⟨7, by norm_num, ?_⟩
  have hs : sigma 285 = 480 := by decide
  rw [hs]
  norm_num
private theorem exists_286 (_h1 : 1 ≤ 286) :
    ∃ k : ℕ, k ≤ 286 ∧ Nat.Prime (k * sigma 286 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 286 = 504 := by decide
  rw [hs]
  norm_num
private theorem exists_287 (_h1 : 1 ≤ 287) :
    ∃ k : ℕ, k ≤ 287 ∧ Nat.Prime (k * sigma 287 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 287 = 336 := by decide
  rw [hs]
  norm_num
private theorem exists_288 (_h1 : 1 ≤ 288) :
    ∃ k : ℕ, k ≤ 288 ∧ Nat.Prime (k * sigma 288 + 1) := by
  refine ⟨8, by norm_num, ?_⟩
  have hs : sigma 288 = 819 := by decide
  rw [hs]
  norm_num
private theorem exists_289 (_h1 : 1 ≤ 289) :
    ∃ k : ℕ, k ≤ 289 ∧ Nat.Prime (k * sigma 289 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  have hs : sigma 289 = 307 := by decide
  rw [hs]
  norm_num
private theorem exists_290 (_h1 : 1 ≤ 290) :
    ∃ k : ℕ, k ≤ 290 ∧ Nat.Prime (k * sigma 290 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 290 = 540 := by decide
  rw [hs]
  norm_num
private theorem exists_291 (_h1 : 1 ≤ 291) :
    ∃ k : ℕ, k ≤ 291 ∧ Nat.Prime (k * sigma 291 + 1) := by
  refine ⟨8, by norm_num, ?_⟩
  have hs : sigma 291 = 392 := by decide
  rw [hs]
  norm_num
private theorem exists_292 (_h1 : 1 ≤ 292) :
    ∃ k : ℕ, k ≤ 292 ∧ Nat.Prime (k * sigma 292 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 292 = 518 := by decide
  rw [hs]
  norm_num
private theorem exists_293 (_h1 : 1 ≤ 293) :
    ∃ k : ℕ, k ≤ 293 ∧ Nat.Prime (k * sigma 293 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 293 = 294 := by decide
  rw [hs]
  norm_num
private theorem exists_294 (_h1 : 1 ≤ 294) :
    ∃ k : ℕ, k ≤ 294 ∧ Nat.Prime (k * sigma 294 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 294 = 684 := by decide
  rw [hs]
  norm_num
private theorem exists_295 (_h1 : 1 ≤ 295) :
    ∃ k : ℕ, k ≤ 295 ∧ Nat.Prime (k * sigma 295 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 295 = 360 := by decide
  rw [hs]
  norm_num
private theorem exists_296 (_h1 : 1 ≤ 296) :
    ∃ k : ℕ, k ≤ 296 ∧ Nat.Prime (k * sigma 296 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 296 = 570 := by decide
  rw [hs]
  norm_num
private theorem exists_297 (_h1 : 1 ≤ 297) :
    ∃ k : ℕ, k ≤ 297 ∧ Nat.Prime (k * sigma 297 + 1) := by
  refine ⟨7, by norm_num, ?_⟩
  have hs : sigma 297 = 480 := by decide
  rw [hs]
  norm_num
private theorem exists_298 (_h1 : 1 ≤ 298) :
    ∃ k : ℕ, k ≤ 298 ∧ Nat.Prime (k * sigma 298 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  have hs : sigma 298 = 450 := by decide
  rw [hs]
  norm_num
private theorem exists_299 (_h1 : 1 ≤ 299) :
    ∃ k : ℕ, k ≤ 299 ∧ Nat.Prime (k * sigma 299 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 299 = 336 := by decide
  rw [hs]
  norm_num
private theorem exists_300 (_h1 : 1 ≤ 300) :
    ∃ k : ℕ, k ≤ 300 ∧ Nat.Prime (k * sigma 300 + 1) := by
  refine ⟨6, by norm_num, ?_⟩
  have hs : sigma 300 = 868 := by decide
  rw [hs]
  norm_num
private theorem exists_301 (_h1 : 1 ≤ 301) :
    ∃ k : ℕ, k ≤ 301 ∧ Nat.Prime (k * sigma 301 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 301 = 352 := by decide
  rw [hs]
  norm_num
private theorem exists_302 (_h1 : 1 ≤ 302) :
    ∃ k : ℕ, k ≤ 302 ∧ Nat.Prime (k * sigma 302 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 302 = 456 := by decide
  rw [hs]
  norm_num
private theorem exists_303 (_h1 : 1 ≤ 303) :
    ∃ k : ℕ, k ≤ 303 ∧ Nat.Prime (k * sigma 303 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 303 = 408 := by decide
  rw [hs]
  norm_num
private theorem exists_304 (_h1 : 1 ≤ 304) :
    ∃ k : ℕ, k ≤ 304 ∧ Nat.Prime (k * sigma 304 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 304 = 620 := by decide
  rw [hs]
  norm_num
private theorem exists_305 (_h1 : 1 ≤ 305) :
    ∃ k : ℕ, k ≤ 305 ∧ Nat.Prime (k * sigma 305 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 305 = 372 := by decide
  rw [hs]
  norm_num
private theorem exists_306 (_h1 : 1 ≤ 306) :
    ∃ k : ℕ, k ≤ 306 ∧ Nat.Prime (k * sigma 306 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 306 = 702 := by decide
  rw [hs]
  norm_num
private theorem exists_307 (_h1 : 1 ≤ 307) :
    ∃ k : ℕ, k ≤ 307 ∧ Nat.Prime (k * sigma 307 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 307 = 308 := by decide
  rw [hs]
  norm_num
private theorem exists_308 (_h1 : 1 ≤ 308) :
    ∃ k : ℕ, k ≤ 308 ∧ Nat.Prime (k * sigma 308 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 308 = 672 := by decide
  rw [hs]
  norm_num
private theorem exists_309 (_h1 : 1 ≤ 309) :
    ∃ k : ℕ, k ≤ 309 ∧ Nat.Prime (k * sigma 309 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 309 = 416 := by decide
  rw [hs]
  norm_num
private theorem exists_310 (_h1 : 1 ≤ 310) :
    ∃ k : ℕ, k ≤ 310 ∧ Nat.Prime (k * sigma 310 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 310 = 576 := by decide
  rw [hs]
  norm_num
private theorem exists_311 (_h1 : 1 ≤ 311) :
    ∃ k : ℕ, k ≤ 311 ∧ Nat.Prime (k * sigma 311 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 311 = 312 := by decide
  rw [hs]
  norm_num
private theorem exists_312 (_h1 : 1 ≤ 312) :
    ∃ k : ℕ, k ≤ 312 ∧ Nat.Prime (k * sigma 312 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 312 = 840 := by decide
  rw [hs]
  norm_num
private theorem exists_313 (_h1 : 1 ≤ 313) :
    ∃ k : ℕ, k ≤ 313 ∧ Nat.Prime (k * sigma 313 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 313 = 314 := by decide
  rw [hs]
  norm_num
private theorem exists_314 (_h1 : 1 ≤ 314) :
    ∃ k : ℕ, k ≤ 314 ∧ Nat.Prime (k * sigma 314 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 314 = 474 := by decide
  rw [hs]
  norm_num
private theorem exists_315 (_h1 : 1 ≤ 315) :
    ∃ k : ℕ, k ≤ 315 ∧ Nat.Prime (k * sigma 315 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 315 = 624 := by decide
  rw [hs]
  norm_num
private theorem exists_316 (_h1 : 1 ≤ 316) :
    ∃ k : ℕ, k ≤ 316 ∧ Nat.Prime (k * sigma 316 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 316 = 560 := by decide
  rw [hs]
  norm_num
private theorem exists_317 (_h1 : 1 ≤ 317) :
    ∃ k : ℕ, k ≤ 317 ∧ Nat.Prime (k * sigma 317 + 1) := by
  refine ⟨10, by norm_num, ?_⟩
  have hs : sigma 317 = 318 := by decide
  rw [hs]
  norm_num
private theorem exists_318 (_h1 : 1 ≤ 318) :
    ∃ k : ℕ, k ≤ 318 ∧ Nat.Prime (k * sigma 318 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 318 = 648 := by decide
  rw [hs]
  norm_num
private theorem exists_319 (_h1 : 1 ≤ 319) :
    ∃ k : ℕ, k ≤ 319 ∧ Nat.Prime (k * sigma 319 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 319 = 360 := by decide
  rw [hs]
  norm_num
private theorem exists_320 (_h1 : 1 ≤ 320) :
    ∃ k : ℕ, k ≤ 320 ∧ Nat.Prime (k * sigma 320 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 320 = 762 := by decide
  rw [hs]
  norm_num
private theorem exists_321 (_h1 : 1 ≤ 321) :
    ∃ k : ℕ, k ≤ 321 ∧ Nat.Prime (k * sigma 321 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 321 = 432 := by decide
  rw [hs]
  norm_num
private theorem exists_322 (_h1 : 1 ≤ 322) :
    ∃ k : ℕ, k ≤ 322 ∧ Nat.Prime (k * sigma 322 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 322 = 576 := by decide
  rw [hs]
  norm_num
private theorem exists_323 (_h1 : 1 ≤ 323) :
    ∃ k : ℕ, k ≤ 323 ∧ Nat.Prime (k * sigma 323 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 323 = 360 := by decide
  rw [hs]
  norm_num
private theorem exists_324 (_h1 : 1 ≤ 324) :
    ∃ k : ℕ, k ≤ 324 ∧ Nat.Prime (k * sigma 324 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  have hs : sigma 324 = 847 := by decide
  rw [hs]
  norm_num
private theorem exists_325 (_h1 : 1 ≤ 325) :
    ∃ k : ℕ, k ≤ 325 ∧ Nat.Prime (k * sigma 325 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 325 = 434 := by decide
  rw [hs]
  norm_num
private theorem exists_326 (_h1 : 1 ≤ 326) :
    ∃ k : ℕ, k ≤ 326 ∧ Nat.Prime (k * sigma 326 + 1) := by
  refine ⟨6, by norm_num, ?_⟩
  have hs : sigma 326 = 492 := by decide
  rw [hs]
  norm_num
private theorem exists_327 (_h1 : 1 ≤ 327) :
    ∃ k : ℕ, k ≤ 327 ∧ Nat.Prime (k * sigma 327 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 327 = 440 := by decide
  rw [hs]
  norm_num
private theorem exists_328 (_h1 : 1 ≤ 328) :
    ∃ k : ℕ, k ≤ 328 ∧ Nat.Prime (k * sigma 328 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 328 = 630 := by decide
  rw [hs]
  norm_num
private theorem exists_329 (_h1 : 1 ≤ 329) :
    ∃ k : ℕ, k ≤ 329 ∧ Nat.Prime (k * sigma 329 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 329 = 384 := by decide
  rw [hs]
  norm_num
private theorem exists_330 (_h1 : 1 ≤ 330) :
    ∃ k : ℕ, k ≤ 330 ∧ Nat.Prime (k * sigma 330 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 330 = 864 := by decide
  rw [hs]
  norm_num
private theorem exists_331 (_h1 : 1 ≤ 331) :
    ∃ k : ℕ, k ≤ 331 ∧ Nat.Prime (k * sigma 331 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 331 = 332 := by decide
  rw [hs]
  norm_num
private theorem exists_332 (_h1 : 1 ≤ 332) :
    ∃ k : ℕ, k ≤ 332 ∧ Nat.Prime (k * sigma 332 + 1) := by
  refine ⟨6, by norm_num, ?_⟩
  have hs : sigma 332 = 588 := by decide
  rw [hs]
  norm_num
private theorem exists_333 (_h1 : 1 ≤ 333) :
    ∃ k : ℕ, k ≤ 333 ∧ Nat.Prime (k * sigma 333 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 333 = 494 := by decide
  rw [hs]
  norm_num
private theorem exists_334 (_h1 : 1 ≤ 334) :
    ∃ k : ℕ, k ≤ 334 ∧ Nat.Prime (k * sigma 334 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 334 = 504 := by decide
  rw [hs]
  norm_num
private theorem exists_335 (_h1 : 1 ≤ 335) :
    ∃ k : ℕ, k ≤ 335 ∧ Nat.Prime (k * sigma 335 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 335 = 408 := by decide
  rw [hs]
  norm_num
private theorem exists_336 (_h1 : 1 ≤ 336) :
    ∃ k : ℕ, k ≤ 336 ∧ Nat.Prime (k * sigma 336 + 1) := by
  refine ⟨6, by norm_num, ?_⟩
  have hs : sigma 336 = 992 := by decide
  rw [hs]
  norm_num
private theorem exists_337 (_h1 : 1 ≤ 337) :
    ∃ k : ℕ, k ≤ 337 ∧ Nat.Prime (k * sigma 337 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 337 = 338 := by decide
  rw [hs]
  norm_num
private theorem exists_338 (_h1 : 1 ≤ 338) :
    ∃ k : ℕ, k ≤ 338 ∧ Nat.Prime (k * sigma 338 + 1) := by
  refine ⟨14, by norm_num, ?_⟩
  have hs : sigma 338 = 549 := by decide
  rw [hs]
  norm_num
private theorem exists_339 (_h1 : 1 ≤ 339) :
    ∃ k : ℕ, k ≤ 339 ∧ Nat.Prime (k * sigma 339 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 339 = 456 := by decide
  rw [hs]
  norm_num
private theorem exists_340 (_h1 : 1 ≤ 340) :
    ∃ k : ℕ, k ≤ 340 ∧ Nat.Prime (k * sigma 340 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 340 = 756 := by decide
  rw [hs]
  norm_num
private theorem exists_341 (_h1 : 1 ≤ 341) :
    ∃ k : ℕ, k ≤ 341 ∧ Nat.Prime (k * sigma 341 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 341 = 384 := by decide
  rw [hs]
  norm_num
private theorem exists_342 (_h1 : 1 ≤ 342) :
    ∃ k : ℕ, k ≤ 342 ∧ Nat.Prime (k * sigma 342 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 342 = 780 := by decide
  rw [hs]
  norm_num
private theorem exists_343 (_h1 : 1 ≤ 343) :
    ∃ k : ℕ, k ≤ 343 ∧ Nat.Prime (k * sigma 343 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 343 = 400 := by decide
  rw [hs]
  norm_num
private theorem exists_344 (_h1 : 1 ≤ 344) :
    ∃ k : ℕ, k ≤ 344 ∧ Nat.Prime (k * sigma 344 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 344 = 660 := by decide
  rw [hs]
  norm_num
private theorem exists_345 (_h1 : 1 ≤ 345) :
    ∃ k : ℕ, k ≤ 345 ∧ Nat.Prime (k * sigma 345 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 345 = 576 := by decide
  rw [hs]
  norm_num
private theorem exists_346 (_h1 : 1 ≤ 346) :
    ∃ k : ℕ, k ≤ 346 ∧ Nat.Prime (k * sigma 346 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 346 = 522 := by decide
  rw [hs]
  norm_num
private theorem exists_347 (_h1 : 1 ≤ 347) :
    ∃ k : ℕ, k ≤ 347 ∧ Nat.Prime (k * sigma 347 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 347 = 348 := by decide
  rw [hs]
  norm_num
private theorem exists_348 (_h1 : 1 ≤ 348) :
    ∃ k : ℕ, k ≤ 348 ∧ Nat.Prime (k * sigma 348 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 348 = 840 := by decide
  rw [hs]
  norm_num
private theorem exists_349 (_h1 : 1 ≤ 349) :
    ∃ k : ℕ, k ≤ 349 ∧ Nat.Prime (k * sigma 349 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 349 = 350 := by decide
  rw [hs]
  norm_num
private theorem exists_350 (_h1 : 1 ≤ 350) :
    ∃ k : ℕ, k ≤ 350 ∧ Nat.Prime (k * sigma 350 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 350 = 744 := by decide
  rw [hs]
  norm_num
private theorem exists_351 (_h1 : 1 ≤ 351) :
    ∃ k : ℕ, k ≤ 351 ∧ Nat.Prime (k * sigma 351 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 351 = 560 := by decide
  rw [hs]
  norm_num
private theorem exists_352 (_h1 : 1 ≤ 352) :
    ∃ k : ℕ, k ≤ 352 ∧ Nat.Prime (k * sigma 352 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 352 = 756 := by decide
  rw [hs]
  norm_num
private theorem exists_353 (_h1 : 1 ≤ 353) :
    ∃ k : ℕ, k ≤ 353 ∧ Nat.Prime (k * sigma 353 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 353 = 354 := by decide
  rw [hs]
  norm_num
private theorem exists_354 (_h1 : 1 ≤ 354) :
    ∃ k : ℕ, k ≤ 354 ∧ Nat.Prime (k * sigma 354 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 354 = 720 := by decide
  rw [hs]
  norm_num
private theorem exists_355 (_h1 : 1 ≤ 355) :
    ∃ k : ℕ, k ≤ 355 ∧ Nat.Prime (k * sigma 355 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 355 = 432 := by decide
  rw [hs]
  norm_num
private theorem exists_356 (_h1 : 1 ≤ 356) :
    ∃ k : ℕ, k ≤ 356 ∧ Nat.Prime (k * sigma 356 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 356 = 630 := by decide
  rw [hs]
  norm_num
private theorem exists_357 (_h1 : 1 ≤ 357) :
    ∃ k : ℕ, k ≤ 357 ∧ Nat.Prime (k * sigma 357 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 357 = 576 := by decide
  rw [hs]
  norm_num
private theorem exists_358 (_h1 : 1 ≤ 358) :
    ∃ k : ℕ, k ≤ 358 ∧ Nat.Prime (k * sigma 358 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 358 = 540 := by decide
  rw [hs]
  norm_num
private theorem exists_359 (_h1 : 1 ≤ 359) :
    ∃ k : ℕ, k ≤ 359 ∧ Nat.Prime (k * sigma 359 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 359 = 360 := by decide
  rw [hs]
  norm_num
private theorem exists_360 (_h1 : 1 ≤ 360) :
    ∃ k : ℕ, k ≤ 360 ∧ Nat.Prime (k * sigma 360 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 360 = 1170 := by decide
  rw [hs]
  norm_num
private theorem exists_361 (_h1 : 1 ≤ 361) :
    ∃ k : ℕ, k ≤ 361 ∧ Nat.Prime (k * sigma 361 + 1) := by
  refine ⟨6, by norm_num, ?_⟩
  have hs : sigma 361 = 381 := by decide
  rw [hs]
  norm_num
private theorem exists_362 (_h1 : 1 ≤ 362) :
    ∃ k : ℕ, k ≤ 362 ∧ Nat.Prime (k * sigma 362 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 362 = 546 := by decide
  rw [hs]
  norm_num
private theorem exists_363 (_h1 : 1 ≤ 363) :
    ∃ k : ℕ, k ≤ 363 ∧ Nat.Prime (k * sigma 363 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 363 = 532 := by decide
  rw [hs]
  norm_num
private theorem exists_364 (_h1 : 1 ≤ 364) :
    ∃ k : ℕ, k ≤ 364 ∧ Nat.Prime (k * sigma 364 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  have hs : sigma 364 = 784 := by decide
  rw [hs]
  norm_num
private theorem exists_365 (_h1 : 1 ≤ 365) :
    ∃ k : ℕ, k ≤ 365 ∧ Nat.Prime (k * sigma 365 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  have hs : sigma 365 = 444 := by decide
  rw [hs]
  norm_num
private theorem exists_366 (_h1 : 1 ≤ 366) :
    ∃ k : ℕ, k ≤ 366 ∧ Nat.Prime (k * sigma 366 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 366 = 744 := by decide
  rw [hs]
  norm_num
private theorem exists_367 (_h1 : 1 ≤ 367) :
    ∃ k : ℕ, k ≤ 367 ∧ Nat.Prime (k * sigma 367 + 1) := by
  refine ⟨9, by norm_num, ?_⟩
  have hs : sigma 367 = 368 := by decide
  rw [hs]
  norm_num
private theorem exists_368 (_h1 : 1 ≤ 368) :
    ∃ k : ℕ, k ≤ 368 ∧ Nat.Prime (k * sigma 368 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 368 = 744 := by decide
  rw [hs]
  norm_num
private theorem exists_369 (_h1 : 1 ≤ 369) :
    ∃ k : ℕ, k ≤ 369 ∧ Nat.Prime (k * sigma 369 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 369 = 546 := by decide
  rw [hs]
  norm_num
private theorem exists_370 (_h1 : 1 ≤ 370) :
    ∃ k : ℕ, k ≤ 370 ∧ Nat.Prime (k * sigma 370 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 370 = 684 := by decide
  rw [hs]
  norm_num
private theorem exists_371 (_h1 : 1 ≤ 371) :
    ∃ k : ℕ, k ≤ 371 ∧ Nat.Prime (k * sigma 371 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 371 = 432 := by decide
  rw [hs]
  norm_num
private theorem exists_372 (_h1 : 1 ≤ 372) :
    ∃ k : ℕ, k ≤ 372 ∧ Nat.Prime (k * sigma 372 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 372 = 896 := by decide
  rw [hs]
  norm_num
private theorem exists_373 (_h1 : 1 ≤ 373) :
    ∃ k : ℕ, k ≤ 373 ∧ Nat.Prime (k * sigma 373 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 373 = 374 := by decide
  rw [hs]
  norm_num
private theorem exists_374 (_h1 : 1 ≤ 374) :
    ∃ k : ℕ, k ≤ 374 ∧ Nat.Prime (k * sigma 374 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 374 = 648 := by decide
  rw [hs]
  norm_num
private theorem exists_375 (_h1 : 1 ≤ 375) :
    ∃ k : ℕ, k ≤ 375 ∧ Nat.Prime (k * sigma 375 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 375 = 624 := by decide
  rw [hs]
  norm_num
private theorem exists_376 (_h1 : 1 ≤ 376) :
    ∃ k : ℕ, k ≤ 376 ∧ Nat.Prime (k * sigma 376 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 376 = 720 := by decide
  rw [hs]
  norm_num
private theorem exists_377 (_h1 : 1 ≤ 377) :
    ∃ k : ℕ, k ≤ 377 ∧ Nat.Prime (k * sigma 377 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 377 = 420 := by decide
  rw [hs]
  norm_num
private theorem exists_378 (_h1 : 1 ≤ 378) :
    ∃ k : ℕ, k ≤ 378 ∧ Nat.Prime (k * sigma 378 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 378 = 960 := by decide
  rw [hs]
  norm_num
private theorem exists_379 (_h1 : 1 ≤ 379) :
    ∃ k : ℕ, k ≤ 379 ∧ Nat.Prime (k * sigma 379 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 379 = 380 := by decide
  rw [hs]
  norm_num
private theorem exists_380 (_h1 : 1 ≤ 380) :
    ∃ k : ℕ, k ≤ 380 ∧ Nat.Prime (k * sigma 380 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 380 = 840 := by decide
  rw [hs]
  norm_num
private theorem exists_block_231_250 (n : ℕ) (hlo : 231 ≤ n) (hhi : n ≤ 250) (_h1 : 1 ≤ n) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1) := by
  interval_cases n
  · exact exists_231 _h1
  · exact exists_232 _h1
  · exact exists_233 _h1
  · exact exists_234 _h1
  · exact exists_235 _h1
  · exact exists_236 _h1
  · exact exists_237 _h1
  · exact exists_238 _h1
  · exact exists_239 _h1
  · exact exists_240 _h1
  · exact exists_241 _h1
  · exact exists_242 _h1
  · exact exists_243 _h1
  · exact exists_244 _h1
  · exact exists_245 _h1
  · exact exists_246 _h1
  · exact exists_247 _h1
  · exact exists_248 _h1
  · exact exists_249 _h1
  · exact exists_250 _h1
private theorem exists_block_251_270 (n : ℕ) (hlo : 251 ≤ n) (hhi : n ≤ 270) (_h1 : 1 ≤ n) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1) := by
  interval_cases n
  · exact exists_251 _h1
  · exact exists_252 _h1
  · exact exists_253 _h1
  · exact exists_254 _h1
  · exact exists_255 _h1
  · exact exists_256 _h1
  · exact exists_257 _h1
  · exact exists_258 _h1
  · exact exists_259 _h1
  · exact exists_260 _h1
  · exact exists_261 _h1
  · exact exists_262 _h1
  · exact exists_263 _h1
  · exact exists_264 _h1
  · exact exists_265 _h1
  · exact exists_266 _h1
  · exact exists_267 _h1
  · exact exists_268 _h1
  · exact exists_269 _h1
  · exact exists_270 _h1
private theorem exists_block_271_290 (n : ℕ) (hlo : 271 ≤ n) (hhi : n ≤ 290) (_h1 : 1 ≤ n) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1) := by
  interval_cases n
  · exact exists_271 _h1
  · exact exists_272 _h1
  · exact exists_273 _h1
  · exact exists_274 _h1
  · exact exists_275 _h1
  · exact exists_276 _h1
  · exact exists_277 _h1
  · exact exists_278 _h1
  · exact exists_279 _h1
  · exact exists_280 _h1
  · exact exists_281 _h1
  · exact exists_282 _h1
  · exact exists_283 _h1
  · exact exists_284 _h1
  · exact exists_285 _h1
  · exact exists_286 _h1
  · exact exists_287 _h1
  · exact exists_288 _h1
  · exact exists_289 _h1
  · exact exists_290 _h1
private theorem exists_block_291_310 (n : ℕ) (hlo : 291 ≤ n) (hhi : n ≤ 310) (_h1 : 1 ≤ n) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1) := by
  interval_cases n
  · exact exists_291 _h1
  · exact exists_292 _h1
  · exact exists_293 _h1
  · exact exists_294 _h1
  · exact exists_295 _h1
  · exact exists_296 _h1
  · exact exists_297 _h1
  · exact exists_298 _h1
  · exact exists_299 _h1
  · exact exists_300 _h1
  · exact exists_301 _h1
  · exact exists_302 _h1
  · exact exists_303 _h1
  · exact exists_304 _h1
  · exact exists_305 _h1
  · exact exists_306 _h1
  · exact exists_307 _h1
  · exact exists_308 _h1
  · exact exists_309 _h1
  · exact exists_310 _h1
private theorem exists_block_311_330 (n : ℕ) (hlo : 311 ≤ n) (hhi : n ≤ 330) (_h1 : 1 ≤ n) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1) := by
  interval_cases n
  · exact exists_311 _h1
  · exact exists_312 _h1
  · exact exists_313 _h1
  · exact exists_314 _h1
  · exact exists_315 _h1
  · exact exists_316 _h1
  · exact exists_317 _h1
  · exact exists_318 _h1
  · exact exists_319 _h1
  · exact exists_320 _h1
  · exact exists_321 _h1
  · exact exists_322 _h1
  · exact exists_323 _h1
  · exact exists_324 _h1
  · exact exists_325 _h1
  · exact exists_326 _h1
  · exact exists_327 _h1
  · exact exists_328 _h1
  · exact exists_329 _h1
  · exact exists_330 _h1
private theorem exists_block_331_350 (n : ℕ) (hlo : 331 ≤ n) (hhi : n ≤ 350) (_h1 : 1 ≤ n) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1) := by
  interval_cases n
  · exact exists_331 _h1
  · exact exists_332 _h1
  · exact exists_333 _h1
  · exact exists_334 _h1
  · exact exists_335 _h1
  · exact exists_336 _h1
  · exact exists_337 _h1
  · exact exists_338 _h1
  · exact exists_339 _h1
  · exact exists_340 _h1
  · exact exists_341 _h1
  · exact exists_342 _h1
  · exact exists_343 _h1
  · exact exists_344 _h1
  · exact exists_345 _h1
  · exact exists_346 _h1
  · exact exists_347 _h1
  · exact exists_348 _h1
  · exact exists_349 _h1
  · exact exists_350 _h1
private theorem exists_block_351_370 (n : ℕ) (hlo : 351 ≤ n) (hhi : n ≤ 370) (_h1 : 1 ≤ n) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1) := by
  interval_cases n
  · exact exists_351 _h1
  · exact exists_352 _h1
  · exact exists_353 _h1
  · exact exists_354 _h1
  · exact exists_355 _h1
  · exact exists_356 _h1
  · exact exists_357 _h1
  · exact exists_358 _h1
  · exact exists_359 _h1
  · exact exists_360 _h1
  · exact exists_361 _h1
  · exact exists_362 _h1
  · exact exists_363 _h1
  · exact exists_364 _h1
  · exact exists_365 _h1
  · exact exists_366 _h1
  · exact exists_367 _h1
  · exact exists_368 _h1
  · exact exists_369 _h1
  · exact exists_370 _h1
private theorem exists_block_371_380 (n : ℕ) (hlo : 371 ≤ n) (hhi : n ≤ 380) (_h1 : 1 ≤ n) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1) := by
  interval_cases n
  · exact exists_371 _h1
  · exact exists_372 _h1
  · exact exists_373 _h1
  · exact exists_374 _h1
  · exact exists_375 _h1
  · exact exists_376 _h1
  · exact exists_377 _h1
  · exact exists_378 _h1
  · exact exists_379 _h1
  · exact exists_380 _h1

private theorem exists_of_range (n : ℕ) (hn : 230 < n) (hN : n ≤ 380) (_h1 : 1 ≤ n) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1) := by
  rcases Nat.lt_or_ge n 251 with h251 | h251
  · exact exists_block_231_250 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h251) _h1
  rcases Nat.lt_or_ge n 271 with h271 | h271
  · exact exists_block_251_270 n h251 (Nat.lt_succ_iff.mp h271) _h1
  rcases Nat.lt_or_ge n 291 with h291 | h291
  · exact exists_block_271_290 n h271 (Nat.lt_succ_iff.mp h291) _h1
  rcases Nat.lt_or_ge n 311 with h311 | h311
  · exact exists_block_291_310 n h291 (Nat.lt_succ_iff.mp h311) _h1
  rcases Nat.lt_or_ge n 331 with h331 | h331
  · exact exists_block_311_330 n h311 (Nat.lt_succ_iff.mp h331) _h1
  rcases Nat.lt_or_ge n 351 with h351 | h351
  · exact exists_block_331_350 n h331 (Nat.lt_succ_iff.mp h351) _h1
  rcases Nat.lt_or_ge n 371 with h371 | h371
  · exact exists_block_351_370 n h351 (Nat.lt_succ_iff.mp h371) _h1
  exact exists_block_371_380 n h371 hN _h1

def H1 : Prop :=
  ∀ n : ℕ, 230 < n → n ≤ 380 → 1 ≤ n →
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1)

def H2 : Prop :=
  ∀ n : ℕ, 380 < n → 1 ≤ n →
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1)

theorem H1_holds : H1 := by
  intro n hn hN _h1
  exact exists_of_range n hn hN _h1

theorem main : H1 → H2 → OMA.R_oeis_a072341_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn _h1
  rcases Nat.lt_or_ge 380 n with h | h
  · exact h2 n h _h1
  · exact h1 n hn h _h1

end OMA.R_oeis_a072341_R1_H2_R1_H2_R1_H2_R1
