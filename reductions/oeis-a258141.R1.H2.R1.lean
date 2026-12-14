import OMAReductions.R_oeis_a258141_R1
import Mathlib

/-
  Every n with 250 < n ≤ 400 has r ≤ 5 with n + r = p^2 + q for primes p, q
  with 2p + 3 prime. The leftover is every n > 400.
-/

namespace OMA.R_oeis_a258141_R1_H2_R1

private theorem exists_251 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 251 + r = p ^ 2 + q := by
  refine ⟨1, by decide, 5, 227, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_252 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 252 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 5, 227, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_253 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 253 + r = p ^ 2 + q := by
  refine ⟨1, by decide, 5, 229, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_254 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 254 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 5, 229, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_255 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 255 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 2, 251, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_256 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 256 + r = p ^ 2 + q := by
  refine ⟨2, by decide, 5, 233, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_257 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 257 + r = p ^ 2 + q := by
  refine ⟨1, by decide, 5, 233, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_258 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 258 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 5, 233, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_259 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 259 + r = p ^ 2 + q := by
  refine ⟨1, by decide, 7, 211, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_260 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 260 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 7, 211, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_261 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 261 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 2, 257, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_262 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 262 + r = p ^ 2 + q := by
  refine ⟨2, by decide, 5, 239, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_263 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 263 + r = p ^ 2 + q := by
  refine ⟨1, by decide, 5, 239, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_264 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 264 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 5, 239, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_265 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 265 + r = p ^ 2 + q := by
  refine ⟨1, by decide, 5, 241, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_266 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 266 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 5, 241, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_267 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 267 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 2, 263, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_268 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 268 + r = p ^ 2 + q := by
  refine ⟨2, by decide, 13, 101, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_269 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 269 + r = p ^ 2 + q := by
  refine ⟨1, by decide, 13, 101, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_270 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 270 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 13, 101, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_271 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 271 + r = p ^ 2 + q := by
  refine ⟨1, by decide, 7, 223, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_272 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 272 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 7, 223, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_273 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 273 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 2, 269, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_274 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 274 + r = p ^ 2 + q := by
  refine ⟨1, by decide, 2, 271, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_275 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 275 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 2, 271, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_276 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 276 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 5, 251, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_277 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 277 + r = p ^ 2 + q := by
  refine ⟨1, by decide, 7, 229, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_278 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 278 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 7, 229, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_279 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 279 + r = p ^ 2 + q := by
  refine ⟨2, by decide, 2, 277, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_280 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 280 + r = p ^ 2 + q := by
  refine ⟨1, by decide, 2, 277, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_281 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 281 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 2, 277, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_282 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 282 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 5, 257, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_283 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 283 + r = p ^ 2 + q := by
  refine ⟨2, by decide, 2, 281, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_284 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 284 + r = p ^ 2 + q := by
  refine ⟨1, by decide, 2, 281, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_285 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 285 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 2, 281, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_286 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 286 + r = p ^ 2 + q := by
  refine ⟨1, by decide, 2, 283, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_287 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 287 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 2, 283, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_288 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 288 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 5, 263, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_289 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 289 + r = p ^ 2 + q := by
  refine ⟨1, by decide, 7, 241, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_290 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 290 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 7, 241, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_291 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 291 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 17, 2, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_292 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 292 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 17, 3, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_293 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 293 + r = p ^ 2 + q := by
  refine ⟨1, by decide, 5, 269, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_294 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 294 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 5, 269, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_295 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 295 + r = p ^ 2 + q := by
  refine ⟨1, by decide, 5, 271, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_296 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 296 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 5, 271, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_297 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 297 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 2, 293, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_298 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 298 + r = p ^ 2 + q := by
  refine ⟨2, by decide, 7, 251, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_299 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 299 + r = p ^ 2 + q := by
  refine ⟨1, by decide, 7, 251, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_300 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 300 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 7, 251, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_301 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 301 + r = p ^ 2 + q := by
  refine ⟨1, by decide, 5, 277, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_302 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 302 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 5, 277, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_303 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 303 + r = p ^ 2 + q := by
  refine ⟨3, by decide, 5, 281, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_304 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 304 + r = p ^ 2 + q := by
  refine ⟨2, by decide, 5, 281, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_305 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 305 + r = p ^ 2 + q := by
  refine ⟨1, by decide, 5, 281, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_306 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 306 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 5, 281, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_307 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 307 + r = p ^ 2 + q := by
  refine ⟨1, by decide, 5, 283, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_308 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 308 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 5, 283, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_309 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 309 + r = p ^ 2 + q := by
  refine ⟨2, by decide, 2, 307, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_310 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 310 + r = p ^ 2 + q := by
  refine ⟨1, by decide, 2, 307, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_311 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 311 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 2, 307, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_312 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 312 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 7, 263, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_313 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 313 + r = p ^ 2 + q := by
  refine ⟨2, by decide, 2, 311, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_314 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 314 + r = p ^ 2 + q := by
  refine ⟨1, by decide, 2, 311, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_315 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 315 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 2, 311, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_316 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 316 + r = p ^ 2 + q := by
  refine ⟨1, by decide, 2, 313, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_317 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 317 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 2, 313, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_318 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 318 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 5, 293, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_319 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 319 + r = p ^ 2 + q := by
  refine ⟨1, by decide, 7, 271, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_320 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 320 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 7, 271, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_321 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 321 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 2, 317, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_322 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 322 + r = p ^ 2 + q := by
  refine ⟨4, by decide, 7, 277, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_323 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 323 + r = p ^ 2 + q := by
  refine ⟨3, by decide, 7, 277, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_324 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 324 + r = p ^ 2 + q := by
  refine ⟨2, by decide, 7, 277, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_325 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 325 + r = p ^ 2 + q := by
  refine ⟨1, by decide, 7, 277, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_326 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 326 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 7, 277, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_327 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 327 + r = p ^ 2 + q := by
  refine ⟨3, by decide, 7, 281, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_328 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 328 + r = p ^ 2 + q := by
  refine ⟨2, by decide, 7, 281, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_329 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 329 + r = p ^ 2 + q := by
  refine ⟨1, by decide, 7, 281, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_330 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 330 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 7, 281, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_331 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 331 + r = p ^ 2 + q := by
  refine ⟨1, by decide, 5, 307, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_332 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 332 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 5, 307, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_333 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 333 + r = p ^ 2 + q := by
  refine ⟨2, by decide, 2, 331, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_334 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 334 + r = p ^ 2 + q := by
  refine ⟨1, by decide, 2, 331, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_335 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 335 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 2, 331, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_336 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 336 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 5, 311, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_337 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 337 + r = p ^ 2 + q := by
  refine ⟨1, by decide, 5, 313, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_338 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 338 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 5, 313, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_339 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 339 + r = p ^ 2 + q := by
  refine ⟨2, by decide, 2, 337, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_340 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 340 + r = p ^ 2 + q := by
  refine ⟨1, by decide, 2, 337, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_341 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 341 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 2, 337, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_342 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 342 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 5, 317, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_343 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 343 + r = p ^ 2 + q := by
  refine ⟨5, by decide, 13, 179, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_344 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 344 + r = p ^ 2 + q := by
  refine ⟨4, by decide, 13, 179, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_345 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 345 + r = p ^ 2 + q := by
  refine ⟨3, by decide, 13, 179, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_346 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 346 + r = p ^ 2 + q := by
  refine ⟨2, by decide, 13, 179, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_347 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 347 + r = p ^ 2 + q := by
  refine ⟨1, by decide, 13, 179, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_348 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 348 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 13, 179, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_349 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 349 + r = p ^ 2 + q := by
  refine ⟨1, by decide, 13, 181, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_350 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 350 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 13, 181, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_351 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 351 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 2, 347, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_352 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 352 + r = p ^ 2 + q := by
  refine ⟨1, by decide, 2, 349, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_353 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 353 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 2, 349, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_354 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 354 + r = p ^ 2 + q := by
  refine ⟨2, by decide, 5, 331, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_355 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 355 + r = p ^ 2 + q := by
  refine ⟨1, by decide, 5, 331, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_356 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 356 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 5, 331, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_357 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 357 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 2, 353, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_358 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 358 + r = p ^ 2 + q := by
  refine ⟨2, by decide, 7, 311, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_359 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 359 + r = p ^ 2 + q := by
  refine ⟨1, by decide, 7, 311, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_360 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 360 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 7, 311, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_361 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 361 + r = p ^ 2 + q := by
  refine ⟨1, by decide, 5, 337, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_362 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 362 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 5, 337, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_363 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 363 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 2, 359, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_364 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 364 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 19, 3, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_365 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 365 + r = p ^ 2 + q := by
  refine ⟨1, by decide, 7, 317, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_366 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 366 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 7, 317, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_367 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 367 + r = p ^ 2 + q := by
  refine ⟨1, by decide, 13, 199, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_368 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 368 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 13, 199, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_369 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 369 + r = p ^ 2 + q := by
  refine ⟨2, by decide, 2, 367, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_370 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 370 + r = p ^ 2 + q := by
  refine ⟨1, by decide, 2, 367, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_371 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 371 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 2, 367, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_372 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 372 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 5, 347, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_373 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 373 + r = p ^ 2 + q := by
  refine ⟨1, by decide, 5, 349, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_374 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 374 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 5, 349, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_375 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 375 + r = p ^ 2 + q := by
  refine ⟨2, by decide, 2, 373, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_376 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 376 + r = p ^ 2 + q := by
  refine ⟨1, by decide, 2, 373, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_377 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 377 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 2, 373, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_378 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 378 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 5, 353, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_379 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 379 + r = p ^ 2 + q := by
  refine ⟨1, by decide, 7, 331, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_380 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 380 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 7, 331, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_381 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 381 + r = p ^ 2 + q := by
  refine ⟨2, by decide, 2, 379, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_382 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 382 + r = p ^ 2 + q := by
  refine ⟨1, by decide, 2, 379, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_383 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 383 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 2, 379, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_384 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 384 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 5, 359, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_385 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 385 + r = p ^ 2 + q := by
  refine ⟨1, by decide, 7, 337, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_386 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 386 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 7, 337, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_387 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 387 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 2, 383, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_388 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 388 + r = p ^ 2 + q := by
  refine ⟨2, by decide, 17, 101, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_389 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 389 + r = p ^ 2 + q := by
  refine ⟨1, by decide, 17, 101, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_390 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 390 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 17, 101, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_391 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 391 + r = p ^ 2 + q := by
  refine ⟨1, by decide, 5, 367, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_392 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 392 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 5, 367, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_393 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 393 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 2, 389, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_394 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 394 + r = p ^ 2 + q := by
  refine ⟨2, by decide, 7, 347, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_395 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 395 + r = p ^ 2 + q := by
  refine ⟨1, by decide, 7, 347, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_396 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 396 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 7, 347, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_397 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 397 + r = p ^ 2 + q := by
  refine ⟨1, by decide, 5, 373, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_398 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 398 + r = p ^ 2 + q := by
  refine ⟨0, by decide, 5, 373, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_399 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 399 + r = p ^ 2 + q := by
  refine ⟨2, by decide, 2, 397, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_400 :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ 400 + r = p ^ 2 + q := by
  refine ⟨1, by decide, 2, 397, by norm_num, by norm_num, by norm_num, by decide⟩

private theorem exists_block_251_270 (n : ℕ) (hlo : 251 ≤ n) (hhi : n ≤ 270) :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ n + r = p ^ 2 + q := by
  interval_cases n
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
private theorem exists_block_271_290 (n : ℕ) (hlo : 271 ≤ n) (hhi : n ≤ 290) :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ n + r = p ^ 2 + q := by
  interval_cases n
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
private theorem exists_block_291_310 (n : ℕ) (hlo : 291 ≤ n) (hhi : n ≤ 310) :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ n + r = p ^ 2 + q := by
  interval_cases n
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
private theorem exists_block_311_330 (n : ℕ) (hlo : 311 ≤ n) (hhi : n ≤ 330) :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ n + r = p ^ 2 + q := by
  interval_cases n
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
private theorem exists_block_331_350 (n : ℕ) (hlo : 331 ≤ n) (hhi : n ≤ 350) :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ n + r = p ^ 2 + q := by
  interval_cases n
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
private theorem exists_block_351_370 (n : ℕ) (hlo : 351 ≤ n) (hhi : n ≤ 370) :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ n + r = p ^ 2 + q := by
  interval_cases n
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
private theorem exists_block_371_390 (n : ℕ) (hlo : 371 ≤ n) (hhi : n ≤ 390) :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ n + r = p ^ 2 + q := by
  interval_cases n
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
  · exact exists_381
  · exact exists_382
  · exact exists_383
  · exact exists_384
  · exact exists_385
  · exact exists_386
  · exact exists_387
  · exact exists_388
  · exact exists_389
  · exact exists_390
private theorem exists_block_391_400 (n : ℕ) (hlo : 391 ≤ n) (hhi : n ≤ 400) :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ n + r = p ^ 2 + q := by
  interval_cases n
  · exact exists_391
  · exact exists_392
  · exact exists_393
  · exact exists_394
  · exact exists_395
  · exact exists_396
  · exact exists_397
  · exact exists_398
  · exact exists_399
  · exact exists_400

private theorem exists_of_range (n : ℕ) (hn : 250 < n) (hN : n ≤ 400) :
    ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ n + r = p ^ 2 + q := by
  have hlo : 251 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 400 := hN
  rcases Nat.lt_or_ge n 271 with hcut271 | hcut271
  · exact exists_block_251_270 n hlo (Nat.lt_succ_iff.mp hcut271)
  rcases Nat.lt_or_ge n 291 with hcut291 | hcut291
  · exact exists_block_271_290 n hcut271 (Nat.lt_succ_iff.mp hcut291)
  rcases Nat.lt_or_ge n 311 with hcut311 | hcut311
  · exact exists_block_291_310 n hcut291 (Nat.lt_succ_iff.mp hcut311)
  rcases Nat.lt_or_ge n 331 with hcut331 | hcut331
  · exact exists_block_311_330 n hcut311 (Nat.lt_succ_iff.mp hcut331)
  rcases Nat.lt_or_ge n 351 with hcut351 | hcut351
  · exact exists_block_331_350 n hcut331 (Nat.lt_succ_iff.mp hcut351)
  rcases Nat.lt_or_ge n 371 with hcut371 | hcut371
  · exact exists_block_351_370 n hcut351 (Nat.lt_succ_iff.mp hcut371)
  rcases Nat.lt_or_ge n 391 with hcut391 | hcut391
  · exact exists_block_371_390 n hcut371 (Nat.lt_succ_iff.mp hcut391)
  exact exists_block_391_400 n hcut391 hhi

def H1 : Prop :=
  ∀ n : ℕ, 250 < n → n ≤ 400 → 0 < n → ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ n + r = p ^ 2 + q

def H2 : Prop :=
  ∀ n : ℕ, 400 < n → 0 < n → ∃ r : ℕ, r ≤ 5 ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (2 * p + 3).Prime ∧ n + r = p ^ 2 + q

theorem H1_holds : H1 := by
  intro n hn hN _
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a258141_R1.H2 := by
  intro h1 h2 n hn h0
  rcases Nat.lt_or_ge 400 n with h | h
  · exact h2 n h h0
  · exact h1 n hn h h0

end OMA.R_oeis_a258141_R1_H2_R1
