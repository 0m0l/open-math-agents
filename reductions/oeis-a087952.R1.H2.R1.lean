import OMAReductions.R_oeis_a087952_R1
import Mathlib

/-
  Every n with 250 < n ≤ 320 has an explicit prime p ≡ 1 [mod n] strictly
  between n^2 and 2 n^2. The leftover is the same existence claim for every n > 320.
-/

namespace OMA.R_oeis_a087952_R1_H2_R1

private theorem prime_64513 : Nat.Prime 64513 := by norm_num
private theorem prime_65537 : Nat.Prime 65537 := by norm_num
private theorem prime_66041 : Nat.Prime 66041 := by norm_num
private theorem prime_66301 : Nat.Prime 66301 := by norm_num
private theorem prime_66821 : Nat.Prime 66821 := by norm_num
private theorem prime_67339 : Nat.Prime 67339 := by norm_num
private theorem prime_67601 : Nat.Prime 67601 := by norm_num
private theorem prime_68311 : Nat.Prime 68311 := by norm_num
private theorem prime_69427 : Nat.Prime 69427 := by norm_num
private theorem prime_69431 : Nat.Prime 69431 := by norm_num
private theorem prime_69697 : Nat.Prime 69697 := by norm_num
private theorem prime_69779 : Nat.Prime 69779 := by norm_num
private theorem prime_69931 : Nat.Prime 69931 := by norm_num
private theorem prime_69959 : Nat.Prime 69959 := by norm_num
private theorem prime_71023 : Nat.Prime 71023 := by norm_num
private theorem prime_71551 : Nat.Prime 71551 := by norm_num
private theorem prime_72091 : Nat.Prime 72091 := by norm_num
private theorem prime_72901 : Nat.Prime 72901 := by norm_num
private theorem prime_73433 : Nat.Prime 73433 := by norm_num
private theorem prime_74257 : Nat.Prime 74257 := by norm_num
private theorem prime_74797 : Nat.Prime 74797 := by norm_num
private theorem prime_76441 : Nat.Prime 76441 := by norm_num
private theorem prime_77269 : Nat.Prime 77269 := by norm_num
private theorem prime_77551 : Nat.Prime 77551 := by norm_num
private theorem prime_77557 : Nat.Prime 77557 := by norm_num
private theorem prime_77563 : Nat.Prime 77563 := by norm_num
private theorem prime_78121 : Nat.Prime 78121 := by norm_num
private theorem prime_78401 : Nat.Prime 78401 := by norm_num
private theorem prime_79087 : Nat.Prime 79087 := by norm_num
private theorem prime_79777 : Nat.Prime 79777 := by norm_num
private theorem prime_80657 : Nat.Prime 80657 := by norm_num
private theorem prime_80929 : Nat.Prime 80929 := by norm_num
private theorem prime_82651 : Nat.Prime 82651 := by norm_num
private theorem prime_82657 : Nat.Prime 82657 := by norm_num
private theorem prime_83203 : Nat.Prime 83203 := by norm_num
private theorem prime_83227 : Nat.Prime 83227 := by norm_num
private theorem prime_83233 : Nat.Prime 83233 := by norm_num
private theorem prime_84319 : Nat.Prime 84319 := by norm_num
private theorem prime_84389 : Nat.Prime 84389 := by norm_num
private theorem prime_84391 : Nat.Prime 84391 := by norm_num
private theorem prime_86137 : Nat.Prime 86137 := by norm_num
private theorem prime_86143 : Nat.Prime 86143 := by norm_num
private theorem prime_87613 : Nat.Prime 87613 := by norm_num
private theorem prime_87911 : Nat.Prime 87911 := by norm_num
private theorem prime_88801 : Nat.Prime 88801 := by norm_num
private theorem prime_89101 : Nat.Prime 89101 := by norm_num
private theorem prime_90001 : Nat.Prime 90001 := by norm_num
private theorem prime_91397 : Nat.Prime 91397 := by norm_num
private theorem prime_92083 : Nat.Prime 92083 := by norm_num
private theorem prime_92107 : Nat.Prime 92107 := by norm_num
private theorem prime_92111 : Nat.Prime 92111 := by norm_num
private theorem prime_93329 : Nat.Prime 93329 := by norm_num
private theorem prime_93637 : Nat.Prime 93637 := by norm_num
private theorem prime_93887 : Nat.Prime 93887 := by norm_num
private theorem prime_93941 : Nat.Prime 93941 := by norm_num
private theorem prime_95143 : Nat.Prime 95143 := by norm_num
private theorem prime_95789 : Nat.Prime 95789 := by norm_num
private theorem prime_95791 : Nat.Prime 95791 := by norm_num
private theorem prime_97651 : Nat.Prime 97651 := by norm_num
private theorem prime_98597 : Nat.Prime 98597 := by norm_num
private theorem prime_98899 : Nat.Prime 98899 := by norm_num
private theorem prime_98909 : Nat.Prime 98909 := by norm_num
private theorem prime_99469 : Nat.Prime 99469 := by norm_num
private theorem prime_99529 : Nat.Prime 99529 := by norm_num
private theorem prime_100801 : Nat.Prime 100801 := by norm_num
private theorem prime_102079 : Nat.Prime 102079 := by norm_num
private theorem prime_102701 : Nat.Prime 102701 := by norm_num
private theorem prime_103357 : Nat.Prime 103357 := by norm_num
private theorem prime_103681 : Nat.Prime 103681 := by norm_num
private theorem prime_109049 : Nat.Prime 109049 := by norm_num

private theorem exists_251 :
    ∃ p : ℕ, p.Prime ∧ p % 251 = 1 ∧ 251 ^ 2 < p ∧ p < 2 * 251 ^ 2 :=
  ⟨69779, prime_69779, by norm_num, by norm_num, by norm_num⟩
private theorem exists_252 :
    ∃ p : ℕ, p.Prime ∧ p % 252 = 1 ∧ 252 ^ 2 < p ∧ p < 2 * 252 ^ 2 :=
  ⟨64513, prime_64513, by norm_num, by norm_num, by norm_num⟩
private theorem exists_253 :
    ∃ p : ℕ, p.Prime ∧ p % 253 = 1 ∧ 253 ^ 2 < p ∧ p < 2 * 253 ^ 2 :=
  ⟨68311, prime_68311, by norm_num, by norm_num, by norm_num⟩
private theorem exists_254 :
    ∃ p : ℕ, p.Prime ∧ p % 254 = 1 ∧ 254 ^ 2 < p ∧ p < 2 * 254 ^ 2 :=
  ⟨66041, prime_66041, by norm_num, by norm_num, by norm_num⟩
private theorem exists_255 :
    ∃ p : ℕ, p.Prime ∧ p % 255 = 1 ∧ 255 ^ 2 < p ∧ p < 2 * 255 ^ 2 :=
  ⟨66301, prime_66301, by norm_num, by norm_num, by norm_num⟩
private theorem exists_256 :
    ∃ p : ℕ, p.Prime ∧ p % 256 = 1 ∧ 256 ^ 2 < p ∧ p < 2 * 256 ^ 2 :=
  ⟨65537, prime_65537, by norm_num, by norm_num, by norm_num⟩
private theorem exists_257 :
    ∃ p : ℕ, p.Prime ∧ p % 257 = 1 ∧ 257 ^ 2 < p ∧ p < 2 * 257 ^ 2 :=
  ⟨66821, prime_66821, by norm_num, by norm_num, by norm_num⟩
private theorem exists_258 :
    ∃ p : ℕ, p.Prime ∧ p % 258 = 1 ∧ 258 ^ 2 < p ∧ p < 2 * 258 ^ 2 :=
  ⟨67339, prime_67339, by norm_num, by norm_num, by norm_num⟩
private theorem exists_259 :
    ∃ p : ℕ, p.Prime ∧ p % 259 = 1 ∧ 259 ^ 2 < p ∧ p < 2 * 259 ^ 2 :=
  ⟨69931, prime_69931, by norm_num, by norm_num, by norm_num⟩
private theorem exists_260 :
    ∃ p : ℕ, p.Prime ∧ p % 260 = 1 ∧ 260 ^ 2 < p ∧ p < 2 * 260 ^ 2 :=
  ⟨67601, prime_67601, by norm_num, by norm_num, by norm_num⟩
private theorem exists_261 :
    ∃ p : ℕ, p.Prime ∧ p % 261 = 1 ∧ 261 ^ 2 < p ∧ p < 2 * 261 ^ 2 :=
  ⟨69427, prime_69427, by norm_num, by norm_num, by norm_num⟩
private theorem exists_262 :
    ∃ p : ℕ, p.Prime ∧ p % 262 = 1 ∧ 262 ^ 2 < p ∧ p < 2 * 262 ^ 2 :=
  ⟨69431, prime_69431, by norm_num, by norm_num, by norm_num⟩
private theorem exists_263 :
    ∃ p : ℕ, p.Prime ∧ p % 263 = 1 ∧ 263 ^ 2 < p ∧ p < 2 * 263 ^ 2 :=
  ⟨69959, prime_69959, by norm_num, by norm_num, by norm_num⟩
private theorem exists_264 :
    ∃ p : ℕ, p.Prime ∧ p % 264 = 1 ∧ 264 ^ 2 < p ∧ p < 2 * 264 ^ 2 :=
  ⟨69697, prime_69697, by norm_num, by norm_num, by norm_num⟩
private theorem exists_265 :
    ∃ p : ℕ, p.Prime ∧ p % 265 = 1 ∧ 265 ^ 2 < p ∧ p < 2 * 265 ^ 2 :=
  ⟨71551, prime_71551, by norm_num, by norm_num, by norm_num⟩
private theorem exists_266 :
    ∃ p : ℕ, p.Prime ∧ p % 266 = 1 ∧ 266 ^ 2 < p ∧ p < 2 * 266 ^ 2 :=
  ⟨71023, prime_71023, by norm_num, by norm_num, by norm_num⟩
private theorem exists_267 :
    ∃ p : ℕ, p.Prime ∧ p % 267 = 1 ∧ 267 ^ 2 < p ∧ p < 2 * 267 ^ 2 :=
  ⟨72091, prime_72091, by norm_num, by norm_num, by norm_num⟩
private theorem exists_268 :
    ∃ p : ℕ, p.Prime ∧ p % 268 = 1 ∧ 268 ^ 2 < p ∧ p < 2 * 268 ^ 2 :=
  ⟨73433, prime_73433, by norm_num, by norm_num, by norm_num⟩
private theorem exists_269 :
    ∃ p : ℕ, p.Prime ∧ p % 269 = 1 ∧ 269 ^ 2 < p ∧ p < 2 * 269 ^ 2 :=
  ⟨79087, prime_79087, by norm_num, by norm_num, by norm_num⟩
private theorem exists_270 :
    ∃ p : ℕ, p.Prime ∧ p % 270 = 1 ∧ 270 ^ 2 < p ∧ p < 2 * 270 ^ 2 :=
  ⟨72901, prime_72901, by norm_num, by norm_num, by norm_num⟩
private theorem exists_271 :
    ∃ p : ℕ, p.Prime ∧ p % 271 = 1 ∧ 271 ^ 2 < p ∧ p < 2 * 271 ^ 2 :=
  ⟨74797, prime_74797, by norm_num, by norm_num, by norm_num⟩
private theorem exists_272 :
    ∃ p : ℕ, p.Prime ∧ p % 272 = 1 ∧ 272 ^ 2 < p ∧ p < 2 * 272 ^ 2 :=
  ⟨74257, prime_74257, by norm_num, by norm_num, by norm_num⟩
private theorem exists_273 :
    ∃ p : ℕ, p.Prime ∧ p % 273 = 1 ∧ 273 ^ 2 < p ∧ p < 2 * 273 ^ 2 :=
  ⟨76441, prime_76441, by norm_num, by norm_num, by norm_num⟩
private theorem exists_274 :
    ∃ p : ℕ, p.Prime ∧ p % 274 = 1 ∧ 274 ^ 2 < p ∧ p < 2 * 274 ^ 2 :=
  ⟨77269, prime_77269, by norm_num, by norm_num, by norm_num⟩
private theorem exists_275 :
    ∃ p : ℕ, p.Prime ∧ p % 275 = 1 ∧ 275 ^ 2 < p ∧ p < 2 * 275 ^ 2 :=
  ⟨77551, prime_77551, by norm_num, by norm_num, by norm_num⟩
private theorem exists_276 :
    ∃ p : ℕ, p.Prime ∧ p % 276 = 1 ∧ 276 ^ 2 < p ∧ p < 2 * 276 ^ 2 :=
  ⟨77557, prime_77557, by norm_num, by norm_num, by norm_num⟩
private theorem exists_277 :
    ∃ p : ℕ, p.Prime ∧ p % 277 = 1 ∧ 277 ^ 2 < p ∧ p < 2 * 277 ^ 2 :=
  ⟨79777, prime_79777, by norm_num, by norm_num, by norm_num⟩
private theorem exists_278 :
    ∃ p : ℕ, p.Prime ∧ p % 278 = 1 ∧ 278 ^ 2 < p ∧ p < 2 * 278 ^ 2 :=
  ⟨77563, prime_77563, by norm_num, by norm_num, by norm_num⟩
private theorem exists_279 :
    ∃ p : ℕ, p.Prime ∧ p % 279 = 1 ∧ 279 ^ 2 < p ∧ p < 2 * 279 ^ 2 :=
  ⟨78121, prime_78121, by norm_num, by norm_num, by norm_num⟩
private theorem exists_280 :
    ∃ p : ℕ, p.Prime ∧ p % 280 = 1 ∧ 280 ^ 2 < p ∧ p < 2 * 280 ^ 2 :=
  ⟨78401, prime_78401, by norm_num, by norm_num, by norm_num⟩
private theorem exists_281 :
    ∃ p : ℕ, p.Prime ∧ p % 281 = 1 ∧ 281 ^ 2 < p ∧ p < 2 * 281 ^ 2 :=
  ⟨80929, prime_80929, by norm_num, by norm_num, by norm_num⟩
private theorem exists_282 :
    ∃ p : ℕ, p.Prime ∧ p % 282 = 1 ∧ 282 ^ 2 < p ∧ p < 2 * 282 ^ 2 :=
  ⟨84319, prime_84319, by norm_num, by norm_num, by norm_num⟩
private theorem exists_283 :
    ∃ p : ℕ, p.Prime ∧ p % 283 = 1 ∧ 283 ^ 2 < p ∧ p < 2 * 283 ^ 2 :=
  ⟨83203, prime_83203, by norm_num, by norm_num, by norm_num⟩
private theorem exists_284 :
    ∃ p : ℕ, p.Prime ∧ p % 284 = 1 ∧ 284 ^ 2 < p ∧ p < 2 * 284 ^ 2 :=
  ⟨80657, prime_80657, by norm_num, by norm_num, by norm_num⟩
private theorem exists_285 :
    ∃ p : ℕ, p.Prime ∧ p % 285 = 1 ∧ 285 ^ 2 < p ∧ p < 2 * 285 ^ 2 :=
  ⟨82651, prime_82651, by norm_num, by norm_num, by norm_num⟩
private theorem exists_286 :
    ∃ p : ℕ, p.Prime ∧ p % 286 = 1 ∧ 286 ^ 2 < p ∧ p < 2 * 286 ^ 2 :=
  ⟨83227, prime_83227, by norm_num, by norm_num, by norm_num⟩
private theorem exists_287 :
    ∃ p : ℕ, p.Prime ∧ p % 287 = 1 ∧ 287 ^ 2 < p ∧ p < 2 * 287 ^ 2 :=
  ⟨82657, prime_82657, by norm_num, by norm_num, by norm_num⟩
private theorem exists_288 :
    ∃ p : ℕ, p.Prime ∧ p % 288 = 1 ∧ 288 ^ 2 < p ∧ p < 2 * 288 ^ 2 :=
  ⟨83233, prime_83233, by norm_num, by norm_num, by norm_num⟩
private theorem exists_289 :
    ∃ p : ℕ, p.Prime ∧ p % 289 = 1 ∧ 289 ^ 2 < p ∧ p < 2 * 289 ^ 2 :=
  ⟨84389, prime_84389, by norm_num, by norm_num, by norm_num⟩
private theorem exists_290 :
    ∃ p : ℕ, p.Prime ∧ p % 290 = 1 ∧ 290 ^ 2 < p ∧ p < 2 * 290 ^ 2 :=
  ⟨84391, prime_84391, by norm_num, by norm_num, by norm_num⟩
private theorem exists_291 :
    ∃ p : ℕ, p.Prime ∧ p % 291 = 1 ∧ 291 ^ 2 < p ∧ p < 2 * 291 ^ 2 :=
  ⟨86137, prime_86137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_292 :
    ∃ p : ℕ, p.Prime ∧ p % 292 = 1 ∧ 292 ^ 2 < p ∧ p < 2 * 292 ^ 2 :=
  ⟨91397, prime_91397, by norm_num, by norm_num, by norm_num⟩
private theorem exists_293 :
    ∃ p : ℕ, p.Prime ∧ p % 293 = 1 ∧ 293 ^ 2 < p ∧ p < 2 * 293 ^ 2 :=
  ⟨86143, prime_86143, by norm_num, by norm_num, by norm_num⟩
private theorem exists_294 :
    ∃ p : ℕ, p.Prime ∧ p % 294 = 1 ∧ 294 ^ 2 < p ∧ p < 2 * 294 ^ 2 :=
  ⟨87613, prime_87613, by norm_num, by norm_num, by norm_num⟩
private theorem exists_295 :
    ∃ p : ℕ, p.Prime ∧ p % 295 = 1 ∧ 295 ^ 2 < p ∧ p < 2 * 295 ^ 2 :=
  ⟨87911, prime_87911, by norm_num, by norm_num, by norm_num⟩
private theorem exists_296 :
    ∃ p : ℕ, p.Prime ∧ p % 296 = 1 ∧ 296 ^ 2 < p ∧ p < 2 * 296 ^ 2 :=
  ⟨88801, prime_88801, by norm_num, by norm_num, by norm_num⟩
private theorem exists_297 :
    ∃ p : ℕ, p.Prime ∧ p % 297 = 1 ∧ 297 ^ 2 < p ∧ p < 2 * 297 ^ 2 :=
  ⟨89101, prime_89101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_298 :
    ∃ p : ℕ, p.Prime ∧ p % 298 = 1 ∧ 298 ^ 2 < p ∧ p < 2 * 298 ^ 2 :=
  ⟨92083, prime_92083, by norm_num, by norm_num, by norm_num⟩
private theorem exists_299 :
    ∃ p : ℕ, p.Prime ∧ p % 299 = 1 ∧ 299 ^ 2 < p ∧ p < 2 * 299 ^ 2 :=
  ⟨93887, prime_93887, by norm_num, by norm_num, by norm_num⟩
private theorem exists_300 :
    ∃ p : ℕ, p.Prime ∧ p % 300 = 1 ∧ 300 ^ 2 < p ∧ p < 2 * 300 ^ 2 :=
  ⟨90001, prime_90001, by norm_num, by norm_num, by norm_num⟩
private theorem exists_301 :
    ∃ p : ℕ, p.Prime ∧ p % 301 = 1 ∧ 301 ^ 2 < p ∧ p < 2 * 301 ^ 2 :=
  ⟨92107, prime_92107, by norm_num, by norm_num, by norm_num⟩
private theorem exists_302 :
    ∃ p : ℕ, p.Prime ∧ p % 302 = 1 ∧ 302 ^ 2 < p ∧ p < 2 * 302 ^ 2 :=
  ⟨92111, prime_92111, by norm_num, by norm_num, by norm_num⟩
private theorem exists_303 :
    ∃ p : ℕ, p.Prime ∧ p % 303 = 1 ∧ 303 ^ 2 < p ∧ p < 2 * 303 ^ 2 :=
  ⟨95143, prime_95143, by norm_num, by norm_num, by norm_num⟩
private theorem exists_304 :
    ∃ p : ℕ, p.Prime ∧ p % 304 = 1 ∧ 304 ^ 2 < p ∧ p < 2 * 304 ^ 2 :=
  ⟨93329, prime_93329, by norm_num, by norm_num, by norm_num⟩
private theorem exists_305 :
    ∃ p : ℕ, p.Prime ∧ p % 305 = 1 ∧ 305 ^ 2 < p ∧ p < 2 * 305 ^ 2 :=
  ⟨93941, prime_93941, by norm_num, by norm_num, by norm_num⟩
private theorem exists_306 :
    ∃ p : ℕ, p.Prime ∧ p % 306 = 1 ∧ 306 ^ 2 < p ∧ p < 2 * 306 ^ 2 :=
  ⟨93637, prime_93637, by norm_num, by norm_num, by norm_num⟩
private theorem exists_307 :
    ∃ p : ℕ, p.Prime ∧ p % 307 = 1 ∧ 307 ^ 2 < p ∧ p < 2 * 307 ^ 2 :=
  ⟨99469, prime_99469, by norm_num, by norm_num, by norm_num⟩
private theorem exists_308 :
    ∃ p : ℕ, p.Prime ∧ p % 308 = 1 ∧ 308 ^ 2 < p ∧ p < 2 * 308 ^ 2 :=
  ⟨95789, prime_95789, by norm_num, by norm_num, by norm_num⟩
private theorem exists_309 :
    ∃ p : ℕ, p.Prime ∧ p % 309 = 1 ∧ 309 ^ 2 < p ∧ p < 2 * 309 ^ 2 :=
  ⟨95791, prime_95791, by norm_num, by norm_num, by norm_num⟩
private theorem exists_310 :
    ∃ p : ℕ, p.Prime ∧ p % 310 = 1 ∧ 310 ^ 2 < p ∧ p < 2 * 310 ^ 2 :=
  ⟨97651, prime_97651, by norm_num, by norm_num, by norm_num⟩
private theorem exists_311 :
    ∃ p : ℕ, p.Prime ∧ p % 311 = 1 ∧ 311 ^ 2 < p ∧ p < 2 * 311 ^ 2 :=
  ⟨98899, prime_98899, by norm_num, by norm_num, by norm_num⟩
private theorem exists_312 :
    ∃ p : ℕ, p.Prime ∧ p % 312 = 1 ∧ 312 ^ 2 < p ∧ p < 2 * 312 ^ 2 :=
  ⟨99529, prime_99529, by norm_num, by norm_num, by norm_num⟩
private theorem exists_313 :
    ∃ p : ℕ, p.Prime ∧ p % 313 = 1 ∧ 313 ^ 2 < p ∧ p < 2 * 313 ^ 2 :=
  ⟨98909, prime_98909, by norm_num, by norm_num, by norm_num⟩
private theorem exists_314 :
    ∃ p : ℕ, p.Prime ∧ p % 314 = 1 ∧ 314 ^ 2 < p ∧ p < 2 * 314 ^ 2 :=
  ⟨98597, prime_98597, by norm_num, by norm_num, by norm_num⟩
private theorem exists_315 :
    ∃ p : ℕ, p.Prime ∧ p % 315 = 1 ∧ 315 ^ 2 < p ∧ p < 2 * 315 ^ 2 :=
  ⟨100801, prime_100801, by norm_num, by norm_num, by norm_num⟩
private theorem exists_316 :
    ∃ p : ℕ, p.Prime ∧ p % 316 = 1 ∧ 316 ^ 2 < p ∧ p < 2 * 316 ^ 2 :=
  ⟨102701, prime_102701, by norm_num, by norm_num, by norm_num⟩
private theorem exists_317 :
    ∃ p : ℕ, p.Prime ∧ p % 317 = 1 ∧ 317 ^ 2 < p ∧ p < 2 * 317 ^ 2 :=
  ⟨109049, prime_109049, by norm_num, by norm_num, by norm_num⟩
private theorem exists_318 :
    ∃ p : ℕ, p.Prime ∧ p % 318 = 1 ∧ 318 ^ 2 < p ∧ p < 2 * 318 ^ 2 :=
  ⟨102079, prime_102079, by norm_num, by norm_num, by norm_num⟩
private theorem exists_319 :
    ∃ p : ℕ, p.Prime ∧ p % 319 = 1 ∧ 319 ^ 2 < p ∧ p < 2 * 319 ^ 2 :=
  ⟨103357, prime_103357, by norm_num, by norm_num, by norm_num⟩
private theorem exists_320 :
    ∃ p : ℕ, p.Prime ∧ p % 320 = 1 ∧ 320 ^ 2 < p ∧ p < 2 * 320 ^ 2 :=
  ⟨103681, prime_103681, by norm_num, by norm_num, by norm_num⟩

private theorem exists_block_251_270 (n : ℕ) (hlo : 251 ≤ n) (hhi : n ≤ 270) :
    ∃ p : ℕ, p.Prime ∧ p % n = 1 ∧ n ^ 2 < p ∧ p < 2 * n ^ 2 := by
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
    ∃ p : ℕ, p.Prime ∧ p % n = 1 ∧ n ^ 2 < p ∧ p < 2 * n ^ 2 := by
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
    ∃ p : ℕ, p.Prime ∧ p % n = 1 ∧ n ^ 2 < p ∧ p < 2 * n ^ 2 := by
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
private theorem exists_block_311_320 (n : ℕ) (hlo : 311 ≤ n) (hhi : n ≤ 320) :
    ∃ p : ℕ, p.Prime ∧ p % n = 1 ∧ n ^ 2 < p ∧ p < 2 * n ^ 2 := by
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

private theorem exists_of_range (n : ℕ) (hn : 250 < n) (hN : n ≤ 320) :
    ∃ p : ℕ, p.Prime ∧ p % n = 1 ∧ n ^ 2 < p ∧ p < 2 * n ^ 2 := by
  have hlo : 251 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 320 := hN
  rcases Nat.lt_or_ge n 271 with hcut271 | hcut271
  · exact exists_block_251_270 n hlo (Nat.lt_succ_iff.mp hcut271)
  rcases Nat.lt_or_ge n 291 with hcut291 | hcut291
  · exact exists_block_271_290 n hcut271 (Nat.lt_succ_iff.mp hcut291)
  rcases Nat.lt_or_ge n 311 with hcut311 | hcut311
  · exact exists_block_291_310 n hcut291 (Nat.lt_succ_iff.mp hcut311)
  exact exists_block_311_320 n hcut311 hhi

def H1 : Prop :=
  ∀ n : ℕ, 250 < n → n ≤ 320 → 1 < n →
    ∃ p : ℕ, p.Prime ∧ p % n = 1 ∧ n ^ 2 < p ∧ p < 2 * n ^ 2

def H2 : Prop :=
  ∀ n : ℕ, 320 < n → 1 < n →
    ∃ p : ℕ, p.Prime ∧ p % n = 1 ∧ n ^ 2 < p ∧ p < 2 * n ^ 2

theorem H1_holds : H1 := by
  intro n hn hN _hn1
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a087952_R1.H2 := by
  intro h1 h2 n hn hn1
  rcases Nat.lt_or_ge 320 n with h | h
  · exact h2 n h hn1
  · exact h1 n hn h hn1

end OMA.R_oeis_a087952_R1_H2_R1
