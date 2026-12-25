import OMAReductions.R_oeis_a350088_R1_H3_R1
import Mathlib

/-! Threshold split for H2 of oeis-a350088.R1.H3.R1 at n = 450 (cases in [301, 450]). -/

namespace OMA.R_oeis_a350088_R1_H3_R1_H2_R1

private theorem exists_301 (hc : 301 % 16 ≠ 0) (hs : ¬ IsSquare 301) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 301 % 2 ∧
      301 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 4, 2, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 2, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_302 (hc : 302 % 16 ≠ 0) (hs : ¬ IsSquare 302) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 302 % 2 ∧
      302 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨17, 0, 1, 1, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 2, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_303 (hc : 303 % 16 ≠ 0) (hs : ¬ IsSquare 303) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 303 % 2 ∧
      303 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 4, 2, 1, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 2, 0, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_304 (hc : 304 % 16 ≠ 0) (hs : ¬ IsSquare 304) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 304 % 2 ∧
      304 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd (by decide) hc
private theorem exists_305 (hc : 305 % 16 ≠ 0) (hs : ¬ IsSquare 305) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 305 % 2 ∧
      305 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨4, 3, 2, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 3, 2, 0, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_306 (hc : 306 % 16 ≠ 0) (hs : ¬ IsSquare 306) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 306 % 2 ∧
      306 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨4, 2, 3, 0, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3, 0, 0, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_307 (hc : 307 % 16 ≠ 0) (hs : ¬ IsSquare 307) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 307 % 2 ∧
      307 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨7, 4, 1, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 2, 1, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_308 (hc : 308 % 16 ≠ 0) (hs : ¬ IsSquare 308) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 308 % 2 ∧
      308 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 3, 3, 2, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 3, 2, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_309 (hc : 309 % 16 ≠ 0) (hs : ¬ IsSquare 309) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 309 % 2 ∧
      309 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨7, 4, 0, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 3, 2, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_310 (hc : 310 % 16 ≠ 0) (hs : ¬ IsSquare 310) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 310 % 2 ∧
      310 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨4, 2, 3, 1, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3, 0, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_311 (hc : 311 % 16 ≠ 0) (hs : ¬ IsSquare 311) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 311 % 2 ∧
      311 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 3, 3, 2, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 3, 2, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_312 (hc : 312 % 16 ≠ 0) (hs : ¬ IsSquare 312) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 312 % 2 ∧
      312 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨7, 4, 0, 0, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 2, 1, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_313 (hc : 313 % 16 ≠ 0) (hs : ¬ IsSquare 313) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 313 % 2 ∧
      313 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨5, 4, 2, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2, 2, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_314 (hc : 314 % 16 ≠ 0) (hs : ¬ IsSquare 314) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 314 % 2 ∧
      314 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨5, 3, 2, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3, 2, 0, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_315 (hc : 315 % 16 ≠ 0) (hs : ¬ IsSquare 315) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 315 % 2 ∧
      315 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 3, 3, 2, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 2, 0, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_316 (hc : 316 % 16 ≠ 0) (hs : ¬ IsSquare 316) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 316 % 2 ∧
      316 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 3, 3, 2, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 3, 2, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_317 (hc : 317 % 16 ≠ 0) (hs : ¬ IsSquare 317) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 317 % 2 ∧
      317 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨5, 4, 2, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 4, 2, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_318 (hc : 318 % 16 ≠ 0) (hs : ¬ IsSquare 318) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 318 % 2 ∧
      318 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 3, 3, 2, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3, 2, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_319 (hc : 319 % 16 ≠ 0) (hs : ¬ IsSquare 319) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 319 % 2 ∧
      319 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨5, 2, 3, 1, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 3, 2, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_320 (hc : 320 % 16 ≠ 0) (hs : ¬ IsSquare 320) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 320 % 2 ∧
      320 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd (by decide) hc
private theorem exists_321 (hc : 321 % 16 ≠ 0) (hs : ¬ IsSquare 321) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 321 % 2 ∧
      321 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 4, 0, 2, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 0, 2, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_322 (hc : 322 % 16 ≠ 0) (hs : ¬ IsSquare 322) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 322 % 2 ∧
      322 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨8, 4, 1, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 0, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_323 (hc : 323 % 16 ≠ 0) (hs : ¬ IsSquare 323) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 323 % 2 ∧
      323 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 4, 1, 2, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 1, 2, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_324 (hc : 324 % 16 ≠ 0) (hs : ¬ IsSquare 324) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 324 % 2 ∧
      324 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd ⟨18, by norm_num⟩ hs
private theorem exists_325 (hc : 325 % 16 ≠ 0) (hs : ¬ IsSquare 325) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 325 % 2 ∧
      325 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 0, 0, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 0, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_326 (hc : 326 % 16 ≠ 0) (hs : ¬ IsSquare 326) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 326 % 2 ∧
      326 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 1, 0, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 0, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_327 (hc : 327 % 16 ≠ 0) (hs : ¬ IsSquare 327) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 327 % 2 ∧
      327 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 0, 1, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 1, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_328 (hc : 328 % 16 ≠ 0) (hs : ¬ IsSquare 328) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 328 % 2 ∧
      328 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 1, 1, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 1, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_329 (hc : 329 % 16 ≠ 0) (hs : ¬ IsSquare 329) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 329 % 2 ∧
      329 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 1, 0, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 0, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_330 (hc : 330 % 16 ≠ 0) (hs : ¬ IsSquare 330) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 330 % 2 ∧
      330 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 4, 1, 2, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 1, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_331 (hc : 331 % 16 ≠ 0) (hs : ¬ IsSquare 331) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 331 % 2 ∧
      331 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 1, 1, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 1, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_332 (hc : 332 % 16 ≠ 0) (hs : ¬ IsSquare 332) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 332 % 2 ∧
      332 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 0, 0, 3, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 0, 2, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_333 (hc : 333 % 16 ≠ 0) (hs : ¬ IsSquare 333) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 333 % 2 ∧
      333 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 1, 0, 3, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 0, 0, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_334 (hc : 334 % 16 ≠ 0) (hs : ¬ IsSquare 334) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 334 % 2 ∧
      334 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 0, 1, 3, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 1, 2, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_335 (hc : 335 % 16 ≠ 0) (hs : ¬ IsSquare 335) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 335 % 2 ∧
      335 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 1, 1, 3, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 0, 2, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_336 (hc : 336 % 16 ≠ 0) (hs : ¬ IsSquare 336) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 336 % 2 ∧
      336 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd (by decide) hc
private theorem exists_337 (hc : 337 % 16 ≠ 0) (hs : ¬ IsSquare 337) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 337 % 2 ∧
      337 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 0, 1, 3, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 0, 3, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_338 (hc : 338 % 16 ≠ 0) (hs : ¬ IsSquare 338) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 338 % 2 ∧
      338 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 1, 1, 3, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 1, 3, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_339 (hc : 339 % 16 ≠ 0) (hs : ¬ IsSquare 339) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 339 % 2 ∧
      339 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 0, 3, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 3, 0, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_340 (hc : 340 % 16 ≠ 0) (hs : ¬ IsSquare 340) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 340 % 2 ∧
      340 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 1, 3, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 3, 0, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_341 (hc : 341 % 16 ≠ 0) (hs : ¬ IsSquare 341) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 341 % 2 ∧
      341 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 2, 0, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 0, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_342 (hc : 342 % 16 ≠ 0) (hs : ¬ IsSquare 342) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 342 % 2 ∧
      342 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 0, 3, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 3, 0, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343 (hc : 343 % 16 ≠ 0) (hs : ¬ IsSquare 343) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 343 % 2 ∧
      343 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 2, 1, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 3, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_344 (hc : 344 % 16 ≠ 0) (hs : ¬ IsSquare 344) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 344 % 2 ∧
      344 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 2, 0, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 3, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_345 (hc : 345 % 16 ≠ 0) (hs : ¬ IsSquare 345) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 345 % 2 ∧
      345 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨4, 4, 1, 2, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 0, 3, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_346 (hc : 346 % 16 ≠ 0) (hs : ¬ IsSquare 346) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 346 % 2 ∧
      346 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 2, 1, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 3, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_347 (hc : 347 % 16 ≠ 0) (hs : ¬ IsSquare 347) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 347 % 2 ∧
      347 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 0, 3, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_348 (hc : 348 % 16 ≠ 0) (hs : ¬ IsSquare 348) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 348 % 2 ∧
      348 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 2, 0, 3, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 3, 0, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_349 (hc : 349 % 16 ≠ 0) (hs : ¬ IsSquare 349) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 349 % 2 ∧
      349 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 2, 0, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 0, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_350 (hc : 350 % 16 ≠ 0) (hs : ¬ IsSquare 350) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 350 % 2 ∧
      350 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 2, 1, 3, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1, 0, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_351 (hc : 351 % 16 ≠ 0) (hs : ¬ IsSquare 351) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 351 % 2 ∧
      351 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 2, 0, 3, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 0, 3, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_352 (hc : 352 % 16 ≠ 0) (hs : ¬ IsSquare 352) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 352 % 2 ∧
      352 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd (by decide) hc
private theorem exists_353 (hc : 353 % 16 ≠ 0) (hs : ¬ IsSquare 353) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 353 % 2 ∧
      353 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 4, 2, 2, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 2, 2, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_354 (hc : 354 % 16 ≠ 0) (hs : ¬ IsSquare 354) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 354 % 2 ∧
      354 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨4, 0, 3, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 1, 3, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_355 (hc : 355 % 16 ≠ 0) (hs : ¬ IsSquare 355) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 355 % 2 ∧
      355 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 2, 3, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 3, 0, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_356 (hc : 356 % 16 ≠ 0) (hs : ¬ IsSquare 356) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 356 % 2 ∧
      356 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 3, 3, 0, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 2, 2, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_357 (hc : 357 % 16 ≠ 0) (hs : ¬ IsSquare 357) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 357 % 2 ∧
      357 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 0, 2, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 2, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_358 (hc : 358 % 16 ≠ 0) (hs : ¬ IsSquare 358) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 358 % 2 ∧
      358 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 1, 2, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 2, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_359 (hc : 359 % 16 ≠ 0) (hs : ¬ IsSquare 359) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 359 % 2 ∧
      359 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 3, 3, 0, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 3, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_360 (hc : 360 % 16 ≠ 0) (hs : ¬ IsSquare 360) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 360 % 2 ∧
      360 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 3, 3, 1, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 2, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_361 (hc : 361 % 16 ≠ 0) (hs : ¬ IsSquare 361) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 361 % 2 ∧
      361 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd ⟨19, by norm_num⟩ hs
private theorem exists_362 (hc : 362 % 16 ≠ 0) (hs : ¬ IsSquare 362) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 362 % 2 ∧
      362 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨6, 0, 1, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 3, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_363 (hc : 363 % 16 ≠ 0) (hs : ¬ IsSquare 363) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 363 % 2 ∧
      363 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 3, 3, 1, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 3, 0, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_364 (hc : 364 % 16 ≠ 0) (hs : ¬ IsSquare 364) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 364 % 2 ∧
      364 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 0, 2, 3, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 2, 2, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_365 (hc : 365 % 16 ≠ 0) (hs : ¬ IsSquare 365) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 365 % 2 ∧
      365 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 1, 2, 3, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 0, 2, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_366 (hc : 366 % 16 ≠ 0) (hs : ¬ IsSquare 366) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 366 % 2 ∧
      366 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 1, 2, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 2, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_367 (hc : 367 % 16 ≠ 0) (hs : ¬ IsSquare 367) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 367 % 2 ∧
      367 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 0, 2, 3, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 2, 2, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_368 (hc : 368 % 16 ≠ 0) (hs : ¬ IsSquare 368) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 368 % 2 ∧
      368 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd (by decide) hc
private theorem exists_369 (hc : 369 % 16 ≠ 0) (hs : ¬ IsSquare 369) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 369 % 2 ∧
      369 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 4, 0, 0, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 2, 3, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_370 (hc : 370 % 16 ≠ 0) (hs : ¬ IsSquare 370) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 370 % 2 ∧
      370 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨4, 2, 3, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2, 3, 0, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_371 (hc : 371 % 16 ≠ 0) (hs : ¬ IsSquare 371) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 371 % 2 ∧
      371 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 4, 1, 0, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 2, 3, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_372 (hc : 372 % 16 ≠ 0) (hs : ¬ IsSquare 372) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 372 % 2 ∧
      372 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 4, 0, 0, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 2, 3, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_373 (hc : 373 % 16 ≠ 0) (hs : ¬ IsSquare 373) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 373 % 2 ∧
      373 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 2, 2, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 2, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_374 (hc : 374 % 16 ≠ 0) (hs : ¬ IsSquare 374) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 374 % 2 ∧
      374 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 4, 1, 0, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2, 3, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_375 (hc : 375 % 16 ≠ 0) (hs : ¬ IsSquare 375) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 375 % 2 ∧
      375 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 4, 1, 1, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 3, 0, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_376 (hc : 376 % 16 ≠ 0) (hs : ¬ IsSquare 376) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 376 % 2 ∧
      376 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 2, 2, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 2, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_377 (hc : 377 % 16 ≠ 0) (hs : ¬ IsSquare 377) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 377 % 2 ∧
      377 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 4, 0, 0, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 2, 3, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_378 (hc : 378 % 16 ≠ 0) (hs : ¬ IsSquare 378) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 378 % 2 ∧
      378 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 4, 1, 1, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2, 1, 3, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_379 (hc : 379 % 16 ≠ 0) (hs : ¬ IsSquare 379) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 379 % 2 ∧
      379 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 4, 1, 0, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 2, 2, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_380 (hc : 380 % 16 ≠ 0) (hs : ¬ IsSquare 380) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 380 % 2 ∧
      380 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 2, 2, 3, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4, 0, 2, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_381 (hc : 381 % 16 ≠ 0) (hs : ¬ IsSquare 381) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 381 % 2 ∧
      381 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 2, 2, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 2, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_382 (hc : 382 % 16 ≠ 0) (hs : ¬ IsSquare 382) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 382 % 2 ∧
      382 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨5, 1, 2, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1, 2, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_383 (hc : 383 % 16 ≠ 0) (hs : ¬ IsSquare 383) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 383 % 2 ∧
      383 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 2, 2, 3, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 0, 2, 3, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_384 (hc : 384 % 16 ≠ 0) (hs : ¬ IsSquare 384) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 384 % 2 ∧
      384 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd (by decide) hc
private theorem exists_385 (hc : 385 % 16 ≠ 0) (hs : ¬ IsSquare 385) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 385 % 2 ∧
      385 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨6, 2, 1, 3, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1, 0, 3, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_386 (hc : 386 % 16 ≠ 0) (hs : ¬ IsSquare 386) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 386 % 2 ∧
      386 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨4, 4, 1, 0, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 0, 1, 3, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_387 (hc : 387 % 16 ≠ 0) (hs : ¬ IsSquare 387) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 387 % 2 ∧
      387 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨7, 0, 3, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 2, 3, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_388 (hc : 388 % 16 ≠ 0) (hs : ¬ IsSquare 388) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 388 % 2 ∧
      388 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 2, 2, 3, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2, 2, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_389 (hc : 389 % 16 ≠ 0) (hs : ¬ IsSquare 389) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 389 % 2 ∧
      389 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨5, 1, 2, 3, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 2, 1, 3, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_390 (hc : 390 % 16 ≠ 0) (hs : ¬ IsSquare 390) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 390 % 2 ∧
      390 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨4, 4, 1, 1, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 2, 3, 0, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_391 (hc : 391 % 16 ≠ 0) (hs : ¬ IsSquare 391) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 391 % 2 ∧
      391 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨6, 3, 3, 0, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 0, 3, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_392 (hc : 392 % 16 ≠ 0) (hs : ¬ IsSquare 392) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 392 % 2 ∧
      392 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨6, 0, 2, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 2, 3, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_393 (hc : 393 % 16 ≠ 0) (hs : ¬ IsSquare 393) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 393 % 2 ∧
      393 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨5, 4, 0, 0, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1, 2, 3, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_394 (hc : 394 % 16 ≠ 0) (hs : ¬ IsSquare 394) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 394 % 2 ∧
      394 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨10, 2, 3, 1, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 2, 3, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_395 (hc : 395 % 16 ≠ 0) (hs : ¬ IsSquare 395) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 395 % 2 ∧
      395 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨4, 2, 2, 3, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 4, 0, 2, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_396 (hc : 396 % 16 ≠ 0) (hs : ¬ IsSquare 396) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 396 % 2 ∧
      396 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨7, 2, 0, 3, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1, 3, 2, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_397 (hc : 397 % 16 ≠ 0) (hs : ¬ IsSquare 397) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 397 % 2 ∧
      397 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨5, 2, 2, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 2, 2, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_398 (hc : 398 % 16 ≠ 0) (hs : ¬ IsSquare 398) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 398 % 2 ∧
      398 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨7, 2, 1, 3, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 3, 3, 0, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_399 (hc : 399 % 16 ≠ 0) (hs : ¬ IsSquare 399) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 399 % 2 ∧
      399 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨5, 4, 1, 1, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2, 2, 3, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_400 (hc : 400 % 16 ≠ 0) (hs : ¬ IsSquare 400) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 400 % 2 ∧
      400 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd (by decide) hc
private theorem exists_401 (hc : 401 % 16 ≠ 0) (hs : ¬ IsSquare 401) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 401 % 2 ∧
      401 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 4, 2, 0, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4, 2, 2, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_402 (hc : 402 % 16 ≠ 0) (hs : ¬ IsSquare 402) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 402 % 2 ∧
      402 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨8, 0, 3, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 2, 1, 3, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_403 (hc : 403 % 16 ≠ 0) (hs : ¬ IsSquare 403) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 403 % 2 ∧
      403 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨7, 2, 3, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 3, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_404 (hc : 404 % 16 ≠ 0) (hs : ¬ IsSquare 404) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 404 % 2 ∧
      404 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 4, 2, 0, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 3, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_405 (hc : 405 % 16 ≠ 0) (hs : ¬ IsSquare 405) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 405 % 2 ∧
      405 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 4, 2, 1, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 0, 2, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_406 (hc : 406 % 16 ≠ 0) (hs : ¬ IsSquare 406) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 406 % 2 ∧
      406 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 3, 0, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 0, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_407 (hc : 407 % 16 ≠ 0) (hs : ¬ IsSquare 407) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 407 % 2 ∧
      407 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨9, 0, 1, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_408 (hc : 408 % 16 ≠ 0) (hs : ¬ IsSquare 408) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 408 % 2 ∧
      408 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 3, 1, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 1, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_409 (hc : 409 % 16 ≠ 0) (hs : ¬ IsSquare 409) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 409 % 2 ∧
      409 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 3, 0, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 0, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_410 (hc : 410 % 16 ≠ 0) (hs : ¬ IsSquare 410) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 410 % 2 ∧
      410 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨6, 4, 1, 1, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 3, 2, 0, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_411 (hc : 411 % 16 ≠ 0) (hs : ¬ IsSquare 411) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 411 % 2 ∧
      411 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 3, 1, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 1, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_412 (hc : 412 % 16 ≠ 0) (hs : ¬ IsSquare 412) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 412 % 2 ∧
      412 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨7, 0, 2, 3, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 3, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_413 (hc : 413 % 16 ≠ 0) (hs : ¬ IsSquare 413) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 413 % 2 ∧
      413 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 3, 0, 3, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 4, 2, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_414 (hc : 414 % 16 ≠ 0) (hs : ¬ IsSquare 414) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 414 % 2 ∧
      414 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 3, 0, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 0, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_415 (hc : 415 % 16 ≠ 0) (hs : ¬ IsSquare 415) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 415 % 2 ∧
      415 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 3, 1, 3, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 2, 0, 3, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_416 (hc : 416 % 16 ≠ 0) (hs : ¬ IsSquare 416) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 416 % 2 ∧
      416 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd (by decide) hc
private theorem exists_417 (hc : 417 % 16 ≠ 0) (hs : ¬ IsSquare 417) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 417 % 2 ∧
      417 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨7, 4, 0, 0, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 0, 3, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_418 (hc : 418 % 16 ≠ 0) (hs : ¬ IsSquare 418) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 418 % 2 ∧
      418 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 3, 1, 3, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 0, 3, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_419 (hc : 419 % 16 ≠ 0) (hs : ¬ IsSquare 419) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 419 % 2 ∧
      419 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 4, 3, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 3, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_420 (hc : 420 % 16 ≠ 0) (hs : ¬ IsSquare 420) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 420 % 2 ∧
      420 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 3, 3, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 3, 0, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_421 (hc : 421 % 16 ≠ 0) (hs : ¬ IsSquare 421) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 421 % 2 ∧
      421 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 3, 0, 3, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 3, 0, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_422 (hc : 422 % 16 ≠ 0) (hs : ¬ IsSquare 422) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 422 % 2 ∧
      422 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 4, 3, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 3, 2, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_423 (hc : 423 % 16 ≠ 0) (hs : ¬ IsSquare 423) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 423 % 2 ∧
      423 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 4, 3, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 3, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_424 (hc : 424 % 16 ≠ 0) (hs : ¬ IsSquare 424) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 424 % 2 ∧
      424 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨10, 0, 0, 3, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 3, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_425 (hc : 425 % 16 ≠ 0) (hs : ¬ IsSquare 425) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 425 % 2 ∧
      425 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨5, 4, 2, 0, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 0, 3, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_426 (hc : 426 % 16 ≠ 0) (hs : ¬ IsSquare 426) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 426 % 2 ∧
      426 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 4, 3, 0, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 3, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_427 (hc : 427 % 16 ≠ 0) (hs : ¬ IsSquare 427) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 427 % 2 ∧
      427 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 4, 3, 0, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 3, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_428 (hc : 428 % 16 ≠ 0) (hs : ¬ IsSquare 428) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 428 % 2 ∧
      428 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 3, 3, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 3, 0, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_429 (hc : 429 % 16 ≠ 0) (hs : ¬ IsSquare 429) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 429 % 2 ∧
      429 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 4, 3, 0, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 4, 0, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_430 (hc : 430 % 16 ≠ 0) (hs : ¬ IsSquare 430) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 430 % 2 ∧
      430 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 4, 3, 1, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 3, 0, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_431 (hc : 431 % 16 ≠ 0) (hs : ¬ IsSquare 431) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 431 % 2 ∧
      431 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 4, 3, 1, 0, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 3, 1, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_432 (hc : 432 % 16 ≠ 0) (hs : ¬ IsSquare 432) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 432 % 2 ∧
      432 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd (by decide) hc
private theorem exists_433 (hc : 433 % 16 ≠ 0) (hs : ¬ IsSquare 433) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 433 % 2 ∧
      433 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 4, 0, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 0, 0, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_434 (hc : 434 % 16 ≠ 0) (hs : ¬ IsSquare 434) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 434 % 2 ∧
      434 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 4, 3, 0, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 3, 1, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_435 (hc : 435 % 16 ≠ 0) (hs : ¬ IsSquare 435) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 435 % 2 ∧
      435 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 4, 1, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 1, 0, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_436 (hc : 436 % 16 ≠ 0) (hs : ¬ IsSquare 436) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 436 % 2 ∧
      436 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 4, 0, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 0, 0, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_437 (hc : 437 % 16 ≠ 0) (hs : ¬ IsSquare 437) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 437 % 2 ∧
      437 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 0, 0, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 0, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_438 (hc : 438 % 16 ≠ 0) (hs : ¬ IsSquare 438) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 438 % 2 ∧
      438 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 1, 0, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 2, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_439 (hc : 439 % 16 ≠ 0) (hs : ¬ IsSquare 439) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 439 % 2 ∧
      439 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 0, 1, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 1, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_440 (hc : 440 % 16 ≠ 0) (hs : ¬ IsSquare 440) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 440 % 2 ∧
      440 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 1, 1, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 0, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_441 (hc : 441 % 16 ≠ 0) (hs : ¬ IsSquare 441) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 441 % 2 ∧
      441 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd ⟨21, by norm_num⟩ hs
private theorem exists_442 (hc : 442 % 16 ≠ 0) (hs : ¬ IsSquare 442) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 442 % 2 ∧
      442 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 0, 1, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 1, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_443 (hc : 443 % 16 ≠ 0) (hs : ¬ IsSquare 443) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 443 % 2 ∧
      443 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨2, 1, 1, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 1, 0, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_444 (hc : 444 % 16 ≠ 0) (hs : ¬ IsSquare 444) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 444 % 2 ∧
      444 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨5, 3, 3, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3, 3, 0, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_445 (hc : 445 % 16 ≠ 0) (hs : ¬ IsSquare 445) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 445 % 2 ∧
      445 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨1, 3, 2, 3, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 0, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_446 (hc : 446 % 16 ≠ 0) (hs : ¬ IsSquare 446) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 446 % 2 ∧
      446 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 1, 0, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 2, 3, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_447 (hc : 447 % 16 ≠ 0) (hs : ¬ IsSquare 447) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 447 % 2 ∧
      447 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨3, 0, 1, 3, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 1, 1, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_448 (hc : 448 % 16 ≠ 0) (hs : ¬ IsSquare 448) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 448 % 2 ∧
      448 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  exact absurd (by decide) hc
private theorem exists_449 (hc : 449 % 16 ≠ 0) (hs : ¬ IsSquare 449) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 449 % 2 ∧
      449 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨7, 4, 2, 0, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 2, 3, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_450 (hc : 450 % 16 ≠ 0) (hs : ¬ IsSquare 450) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = 450 % 2 ∧
      450 = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  intro c hcv
  rcases hcv with rfl | rfl
  · exact ⟨4, 4, 1, 2, 2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 1, 0, 2, by norm_num, by norm_num, by norm_num⟩

private theorem block_301_325 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 325) (h0 : n % 16 ≠ 0) (h1 : ¬ IsSquare n) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = n % 2 ∧
      n = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  interval_cases n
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
private theorem block_326_350 (n : ℕ) (hlo : 326 ≤ n) (hhi : n ≤ 350) (h0 : n % 16 ≠ 0) (h1 : ¬ IsSquare n) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = n % 2 ∧
      n = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  interval_cases n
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
private theorem block_351_375 (n : ℕ) (hlo : 351 ≤ n) (hhi : n ≤ 375) (h0 : n % 16 ≠ 0) (h1 : ¬ IsSquare n) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = n % 2 ∧
      n = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  interval_cases n
  · exact exists_351 h0 h1
  · exact exists_352 h0 h1
  · exact exists_353 h0 h1
  · exact exists_354 h0 h1
  · exact exists_355 h0 h1
  · exact exists_356 h0 h1
  · exact exists_357 h0 h1
  · exact exists_358 h0 h1
  · exact exists_359 h0 h1
  · exact exists_360 h0 h1
  · exact exists_361 h0 h1
  · exact exists_362 h0 h1
  · exact exists_363 h0 h1
  · exact exists_364 h0 h1
  · exact exists_365 h0 h1
  · exact exists_366 h0 h1
  · exact exists_367 h0 h1
  · exact exists_368 h0 h1
  · exact exists_369 h0 h1
  · exact exists_370 h0 h1
  · exact exists_371 h0 h1
  · exact exists_372 h0 h1
  · exact exists_373 h0 h1
  · exact exists_374 h0 h1
  · exact exists_375 h0 h1
private theorem block_376_400 (n : ℕ) (hlo : 376 ≤ n) (hhi : n ≤ 400) (h0 : n % 16 ≠ 0) (h1 : ¬ IsSquare n) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = n % 2 ∧
      n = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  interval_cases n
  · exact exists_376 h0 h1
  · exact exists_377 h0 h1
  · exact exists_378 h0 h1
  · exact exists_379 h0 h1
  · exact exists_380 h0 h1
  · exact exists_381 h0 h1
  · exact exists_382 h0 h1
  · exact exists_383 h0 h1
  · exact exists_384 h0 h1
  · exact exists_385 h0 h1
  · exact exists_386 h0 h1
  · exact exists_387 h0 h1
  · exact exists_388 h0 h1
  · exact exists_389 h0 h1
  · exact exists_390 h0 h1
  · exact exists_391 h0 h1
  · exact exists_392 h0 h1
  · exact exists_393 h0 h1
  · exact exists_394 h0 h1
  · exact exists_395 h0 h1
  · exact exists_396 h0 h1
  · exact exists_397 h0 h1
  · exact exists_398 h0 h1
  · exact exists_399 h0 h1
  · exact exists_400 h0 h1
private theorem block_401_425 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 425) (h0 : n % 16 ≠ 0) (h1 : ¬ IsSquare n) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = n % 2 ∧
      n = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  interval_cases n
  · exact exists_401 h0 h1
  · exact exists_402 h0 h1
  · exact exists_403 h0 h1
  · exact exists_404 h0 h1
  · exact exists_405 h0 h1
  · exact exists_406 h0 h1
  · exact exists_407 h0 h1
  · exact exists_408 h0 h1
  · exact exists_409 h0 h1
  · exact exists_410 h0 h1
  · exact exists_411 h0 h1
  · exact exists_412 h0 h1
  · exact exists_413 h0 h1
  · exact exists_414 h0 h1
  · exact exists_415 h0 h1
  · exact exists_416 h0 h1
  · exact exists_417 h0 h1
  · exact exists_418 h0 h1
  · exact exists_419 h0 h1
  · exact exists_420 h0 h1
  · exact exists_421 h0 h1
  · exact exists_422 h0 h1
  · exact exists_423 h0 h1
  · exact exists_424 h0 h1
  · exact exists_425 h0 h1
private theorem block_426_450 (n : ℕ) (hlo : 426 ≤ n) (hhi : n ≤ 450) (h0 : n % 16 ≠ 0) (h1 : ¬ IsSquare n) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = n % 2 ∧
      n = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  interval_cases n
  · exact exists_426 h0 h1
  · exact exists_427 h0 h1
  · exact exists_428 h0 h1
  · exact exists_429 h0 h1
  · exact exists_430 h0 h1
  · exact exists_431 h0 h1
  · exact exists_432 h0 h1
  · exact exists_433 h0 h1
  · exact exists_434 h0 h1
  · exact exists_435 h0 h1
  · exact exists_436 h0 h1
  · exact exists_437 h0 h1
  · exact exists_438 h0 h1
  · exact exists_439 h0 h1
  · exact exists_440 h0 h1
  · exact exists_441 h0 h1
  · exact exists_442 h0 h1
  · exact exists_443 h0 h1
  · exact exists_444 h0 h1
  · exact exists_445 h0 h1
  · exact exists_446 h0 h1
  · exact exists_447 h0 h1
  · exact exists_448 h0 h1
  · exact exists_449 h0 h1
  · exact exists_450 h0 h1

private theorem of_range (n : ℕ) (hlo : 301 ≤ n) (hN : n ≤ 450) (h0 : n % 16 ≠ 0) (h1 : ¬ IsSquare n) :
    ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = n % 2 ∧
      n = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4 := by
  rcases Nat.lt_or_ge n 326 with h326 | h326
  · exact block_301_325 n hlo (Nat.lt_succ_iff.mp h326) h0 h1
  rcases Nat.lt_or_ge n 351 with h351 | h351
  · exact block_326_350 n h326 (Nat.lt_succ_iff.mp h351) h0 h1
  rcases Nat.lt_or_ge n 376 with h376 | h376
  · exact block_351_375 n h351 (Nat.lt_succ_iff.mp h376) h0 h1
  rcases Nat.lt_or_ge n 401 with h401 | h401
  · exact block_376_400 n h376 (Nat.lt_succ_iff.mp h401) h0 h1
  rcases Nat.lt_or_ge n 426 with h426 | h426
  · exact block_401_425 n h401 (Nat.lt_succ_iff.mp h426) h0 h1
  exact block_426_450 n h426 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 300 < n → n ≤ 450 → n % 16 ≠ 0 → ¬ IsSquare n → ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = n % 2 ∧
      n = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4

def H2 : Prop := ∀ n : ℕ, 450 < n → n % 16 ≠ 0 → ¬ IsSquare n → ∀ c : ℕ, (c = 7 ∨ c = 11) → ∃ t w x y z : ℕ, 0 < t ∧ (t + w + z) % 2 = n % 2 ∧
      n = t ^ 2 + w ^ 4 + 2 * x ^ 4 + 4 * y ^ 4 + c * z ^ 4

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 301 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a350088_R1_H3_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 450
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a350088_R1_H3_R1_H2_R1
