import OMAReductions.R_oeis_a300751_R1
import Mathlib

/-
  Every n with 250 < n ≤ 400 is a sum of four squares with the stated square
  conditions on a linear form in x,y,z. The leftover is the same claim for every n > 400.
-/

namespace OMA.R_oeis_a300751_R1_H2_R1

private theorem exists_251 :
    ∃ x y z w : ℕ, 251 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 11, 11, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_252 :
    ∃ x y z w : ℕ, 252 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 1, 9, 13, by decide, by decide, ⟨7, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_253 :
    ∃ x y z w : ℕ, 253 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 8, 11, 8, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_254 :
    ∃ x y z w : ℕ, 254 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 15, 5, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_255 :
    ∃ x y z w : ℕ, 255 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 9, 7, 11, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_256 :
    ∃ x y z w : ℕ, 256 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨16, 0, 0, 0, by decide, by decide, ⟨4, by decide⟩, Or.inr (Or.inl ⟨0, by decide⟩)⟩
private theorem exists_257 :
    ∃ x y z w : ℕ, 257 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 7, 12, 8, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_258 :
    ∃ x y z w : ℕ, 258 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 8, 5, 13, by decide, by decide, ⟨7, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_259 :
    ∃ x y z w : ℕ, 259 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 1, 1, 16, by decide, by decide, ⟨3, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_260 :
    ∃ x y z w : ℕ, 260 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨3, 1, 15, 5, by decide, by decide, ⟨9, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_261 :
    ∃ x y z w : ℕ, 261 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 12, 9, 6, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_262 :
    ∃ x y z w : ℕ, 262 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 6, 9, 12, by decide, by decide, ⟨8, by decide⟩, Or.inr (Or.inr ⟨3, by decide⟩)⟩
private theorem exists_263 :
    ∃ x y z w : ℕ, 263 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 3, 5, 15, by decide, by decide, ⟨6, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_264 :
    ∃ x y z w : ℕ, 264 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 2, 16, by decide, by decide, ⟨4, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_265 :
    ∃ x y z w : ℕ, 265 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 6, 15, by decide, by decide, ⟨6, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_266 :
    ∃ x y z w : ℕ, 266 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 0, 3, 16, by decide, by decide, ⟨4, by decide⟩, Or.inr (Or.inl ⟨0, by decide⟩)⟩
private theorem exists_267 :
    ∃ x y z w : ℕ, 267 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 1, 12, 11, by decide, by decide, ⟨8, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_268 :
    ∃ x y z w : ℕ, 268 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 8, 2, 14, by decide, by decide, ⟨6, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_269 :
    ∃ x y z w : ℕ, 269 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 8, 14, by decide, by decide, ⟨7, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_270 :
    ∃ x y z w : ℕ, 270 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 16, 3, 2, by decide, by decide, ⟨8, by decide⟩, Or.inr (Or.inl ⟨4, by decide⟩)⟩
private theorem exists_271 :
    ∃ x y z w : ℕ, 271 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 10, 1, 13, by decide, by decide, ⟨6, by decide⟩, Or.inr (Or.inr ⟨1, by decide⟩)⟩
private theorem exists_272 :
    ∃ x y z w : ℕ, 272 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 8, 8, 12, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_273 :
    ∃ x y z w : ℕ, 273 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 13, 2, 10, by decide, by decide, ⟨7, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_274 :
    ∃ x y z w : ℕ, 274 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 11, 12, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_275 :
    ∃ x y z w : ℕ, 275 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 13, 5, 9, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_276 :
    ∃ x y z w : ℕ, 276 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨5, 5, 1, 15, by decide, by decide, ⟨5, by decide⟩, Or.inr (Or.inr ⟨1, by decide⟩)⟩
private theorem exists_277 :
    ∃ x y z w : ℕ, 277 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 1, 4, 16, by decide, by decide, ⟨5, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_278 :
    ∃ x y z w : ℕ, 278 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 15, 7, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_279 :
    ∃ x y z w : ℕ, 279 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 1, 9, 14, by decide, by decide, ⟨7, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_280 :
    ∃ x y z w : ℕ, 280 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 14, 4, 8, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_281 :
    ∃ x y z w : ℕ, 281 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 0, 5, 16, by decide, by decide, ⟨5, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_282 :
    ∃ x y z w : ℕ, 282 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 0, 16, 5, by decide, by decide, ⟨9, by decide⟩, Or.inr (Or.inl ⟨0, by decide⟩)⟩
private theorem exists_283 :
    ∃ x y z w : ℕ, 283 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 7, 3, 15, by decide, by decide, ⟨6, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_284 :
    ∃ x y z w : ℕ, 284 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨3, 1, 15, 7, by decide, by decide, ⟨9, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_285 :
    ∃ x y z w : ℕ, 285 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 5, 2, 16, by decide, by decide, ⟨5, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_286 :
    ∃ x y z w : ℕ, 286 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 13, 8, 7, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_287 :
    ∃ x y z w : ℕ, 287 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 6, 9, 13, by decide, by decide, ⟨8, by decide⟩, Or.inr (Or.inr ⟨3, by decide⟩)⟩
private theorem exists_288 :
    ∃ x y z w : ℕ, 288 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 12, 0, 12, by decide, by decide, ⟨6, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_289 :
    ∃ x y z w : ℕ, 289 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 12, 9, 8, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_290 :
    ∃ x y z w : ℕ, 290 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 0, 0, 17, by decide, by decide, ⟨1, by decide⟩, Or.inr (Or.inl ⟨0, by decide⟩)⟩
private theorem exists_291 :
    ∃ x y z w : ℕ, 291 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 1, 0, 17, by decide, by decide, ⟨2, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_292 :
    ∃ x y z w : ℕ, 292 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 1, 1, 17, by decide, by decide, ⟨3, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_293 :
    ∃ x y z w : ℕ, 293 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 15, 8, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_294 :
    ∃ x y z w : ℕ, 294 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 13, 2, 11, by decide, by decide, ⟨7, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_295 :
    ∃ x y z w : ℕ, 295 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 11, 13, 1, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_296 :
    ∃ x y z w : ℕ, 296 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 6, 16, by decide, by decide, ⟨6, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_297 :
    ∃ x y z w : ℕ, 297 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 2, 17, by decide, by decide, ⟨4, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_298 :
    ∃ x y z w : ℕ, 298 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 0, 17, by decide, by decide, ⟨3, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_299 :
    ∃ x y z w : ℕ, 299 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 11, 13, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_300 :
    ∃ x y z w : ℕ, 300 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 10, 14, 2, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_301 :
    ∃ x y z w : ℕ, 301 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 13, 8, 8, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_302 :
    ∃ x y z w : ℕ, 302 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 16, 3, 6, by decide, by decide, ⟨8, by decide⟩, Or.inr (Or.inl ⟨4, by decide⟩)⟩
private theorem exists_303 :
    ∃ x y z w : ℕ, 303 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 3, 1, 17, by decide, by decide, ⟨4, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_304 :
    ∃ x y z w : ℕ, 304 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨4, 0, 12, 12, by decide, by decide, ⟨8, by decide⟩, Or.inr (Or.inl ⟨0, by decide⟩)⟩
private theorem exists_305 :
    ∃ x y z w : ℕ, 305 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 10, 14, 3, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_306 :
    ∃ x y z w : ℕ, 306 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 12, 9, 9, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_307 :
    ∃ x y z w : ℕ, 307 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨5, 5, 1, 16, by decide, by decide, ⟨5, by decide⟩, Or.inr (Or.inr ⟨1, by decide⟩)⟩
private theorem exists_308 :
    ∃ x y z w : ℕ, 308 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 1, 9, 15, by decide, by decide, ⟨7, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_309 :
    ∃ x y z w : ℕ, 309 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 3, 14, 10, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_310 :
    ∃ x y z w : ℕ, 310 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 15, 9, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_311 :
    ∃ x y z w : ℕ, 311 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨3, 9, 14, 5, by decide, by decide, ⟨10, by decide⟩, Or.inr (Or.inl ⟨3, by decide⟩)⟩
private theorem exists_312 :
    ∃ x y z w : ℕ, 312 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 10, 14, 4, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_313 :
    ∃ x y z w : ℕ, 313 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 12, 0, 13, by decide, by decide, ⟨6, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_314 :
    ∃ x y z w : ℕ, 314 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 0, 5, 17, by decide, by decide, ⟨5, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_315 :
    ∃ x y z w : ℕ, 315 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 5, 17, 1, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_316 :
    ∃ x y z w : ℕ, 316 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 4, 10, 14, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_317 :
    ∃ x y z w : ℕ, 317 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 13, 2, 12, by decide, by decide, ⟨7, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_318 :
    ∃ x y z w : ℕ, 318 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 5, 2, 17, by decide, by decide, ⟨5, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_319 :
    ∃ x y z w : ℕ, 319 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 11, 13, 5, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_320 :
    ∃ x y z w : ℕ, 320 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨16, 0, 0, 8, by decide, by decide, ⟨4, by decide⟩, Or.inr (Or.inl ⟨0, by decide⟩)⟩
private theorem exists_321 :
    ∃ x y z w : ℕ, 321 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 10, 14, 5, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_322 :
    ∃ x y z w : ℕ, 322 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 14, 1, 11, by decide, by decide, ⟨7, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_323 :
    ∃ x y z w : ℕ, 323 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 5, 17, 3, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_324 :
    ∃ x y z w : ℕ, 324 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 8, 8, 14, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_325 :
    ∃ x y z w : ℕ, 325 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 12, 9, 10, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_326 :
    ∃ x y z w : ℕ, 326 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 11, 14, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_327 :
    ∃ x y z w : ℕ, 327 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 1, 1, 18, by decide, by decide, ⟨3, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_328 :
    ∃ x y z w : ℕ, 328 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 18, 2, 0, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_329 :
    ∃ x y z w : ℕ, 329 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 6, 17, by decide, by decide, ⟨6, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_330 :
    ∃ x y z w : ℕ, 330 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 5, 17, 4, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_331 :
    ∃ x y z w : ℕ, 331 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 5, 4, 17, by decide, by decide, ⟨6, by decide⟩, Or.inr (Or.inr ⟨2, by decide⟩)⟩
private theorem exists_332 :
    ∃ x y z w : ℕ, 332 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 2, 18, by decide, by decide, ⟨4, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_333 :
    ∃ x y z w : ℕ, 333 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 0, 18, by decide, by decide, ⟨3, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_334 :
    ∃ x y z w : ℕ, 334 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 17, 6, 3, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_335 :
    ∃ x y z w : ℕ, 335 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨3, 1, 6, 17, by decide, by decide, ⟨6, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_336 :
    ∃ x y z w : ℕ, 336 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨8, 4, 16, 0, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨4, by decide⟩⟩
private theorem exists_337 :
    ∃ x y z w : ℕ, 337 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 7, 12, 12, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_338 :
    ∃ x y z w : ℕ, 338 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 13, 5, 12, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_339 :
    ∃ x y z w : ℕ, 339 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 5, 17, 5, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_340 :
    ∃ x y z w : ℕ, 340 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 12, 0, 14, by decide, by decide, ⟨6, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_341 :
    ∃ x y z w : ℕ, 341 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 17, 6, 4, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_342 :
    ∃ x y z w : ℕ, 342 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 13, 2, 13, by decide, by decide, ⟨7, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_343 :
    ∃ x y z w : ℕ, 343 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 6, 9, 15, by decide, by decide, ⟨8, by decide⟩, Or.inr (Or.inr ⟨3, by decide⟩)⟩
private theorem exists_344 :
    ∃ x y z w : ℕ, 344 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 18, 2, 4, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_345 :
    ∃ x y z w : ℕ, 345 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 8, 5, 16, by decide, by decide, ⟨7, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_346 :
    ∃ x y z w : ℕ, 346 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 12, 9, 11, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_347 :
    ∃ x y z w : ℕ, 347 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 7, 3, 17, by decide, by decide, ⟨6, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_348 :
    ∃ x y z w : ℕ, 348 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨7, 1, 3, 17, by decide, by decide, ⟨5, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_349 :
    ∃ x y z w : ℕ, 349 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 0, 5, 18, by decide, by decide, ⟨5, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_350 :
    ∃ x y z w : ℕ, 350 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 15, 11, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_351 :
    ∃ x y z w : ℕ, 351 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨5, 18, 1, 1, by decide, by decide, ⟨8, by decide⟩, Or.inr (Or.inr ⟨1, by decide⟩)⟩
private theorem exists_352 :
    ∃ x y z w : ℕ, 352 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨8, 4, 16, 4, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨4, by decide⟩⟩
private theorem exists_353 :
    ∃ x y z w : ℕ, 353 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 5, 2, 18, by decide, by decide, ⟨5, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_354 :
    ∃ x y z w : ℕ, 354 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 8, 0, 17, by decide, by decide, ⟨5, by decide⟩, Or.inr (Or.inr ⟨0, by decide⟩)⟩
private theorem exists_355 :
    ∃ x y z w : ℕ, 355 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 11, 15, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_356 :
    ∃ x y z w : ℕ, 356 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨3, 1, 15, 11, by decide, by decide, ⟨9, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_357 :
    ∃ x y z w : ℕ, 357 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 0, 16, 10, by decide, by decide, ⟨9, by decide⟩, Or.inr (Or.inl ⟨0, by decide⟩)⟩
private theorem exists_358 :
    ∃ x y z w : ℕ, 358 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 10, 1, 16, by decide, by decide, ⟨6, by decide⟩, Or.inr (Or.inr ⟨1, by decide⟩)⟩
private theorem exists_359 :
    ∃ x y z w : ℕ, 359 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 9, 7, 15, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_360 :
    ∃ x y z w : ℕ, 360 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 10, 14, 8, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_361 :
    ∃ x y z w : ℕ, 361 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 17, 6, 6, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_362 :
    ∃ x y z w : ℕ, 362 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 8, 17, by decide, by decide, ⟨7, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_363 :
    ∃ x y z w : ℕ, 363 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 5, 17, 7, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_364 :
    ∃ x y z w : ℕ, 364 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 6, 18, by decide, by decide, ⟨6, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_365 :
    ∃ x y z w : ℕ, 365 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 6, 1, 18, by decide, by decide, ⟨5, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_366 :
    ∃ x y z w : ℕ, 366 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 5, 4, 18, by decide, by decide, ⟨6, by decide⟩, Or.inr (Or.inr ⟨2, by decide⟩)⟩
private theorem exists_367 :
    ∃ x y z w : ℕ, 367 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 1, 19, 1, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_368 :
    ∃ x y z w : ℕ, 368 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨8, 12, 4, 12, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨4, by decide⟩⟩
private theorem exists_369 :
    ∃ x y z w : ℕ, 369 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 2, 19, by decide, by decide, ⟨4, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_370 :
    ∃ x y z w : ℕ, 370 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 0, 19, by decide, by decide, ⟨3, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_371 :
    ∃ x y z w : ℕ, 371 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 15, 11, 5, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_372 :
    ∃ x y z w : ℕ, 372 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 1, 9, 17, by decide, by decide, ⟨7, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_373 :
    ∃ x y z w : ℕ, 373 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 15, 12, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_374 :
    ∃ x y z w : ℕ, 374 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 17, 6, 7, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_375 :
    ∃ x y z w : ℕ, 375 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 1, 19, 3, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_376 :
    ∃ x y z w : ℕ, 376 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 4, 10, 16, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_377 :
    ∃ x y z w : ℕ, 377 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 10, 14, 9, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_378 :
    ∃ x y z w : ℕ, 378 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 5, 17, 8, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_379 :
    ∃ x y z w : ℕ, 379 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨3, 1, 15, 12, by decide, by decide, ⟨9, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_380 :
    ∃ x y z w : ℕ, 380 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨3, 11, 9, 13, by decide, by decide, ⟨9, by decide⟩, Or.inr (Or.inr ⟨3, by decide⟩)⟩
private theorem exists_381 :
    ∃ x y z w : ℕ, 381 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 13, 8, 12, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_382 :
    ∃ x y z w : ℕ, 382 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 7, 3, 18, by decide, by decide, ⟨6, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_383 :
    ∃ x y z w : ℕ, 383 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨6, 1, 11, 15, by decide, by decide, ⟨8, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_384 :
    ∃ x y z w : ℕ, 384 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 8, 8, 16, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_385 :
    ∃ x y z w : ℕ, 385 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 8, 11, 14, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_386 :
    ∃ x y z w : ℕ, 386 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 0, 5, 19, by decide, by decide, ⟨5, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_387 :
    ∃ x y z w : ℕ, 387 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 5, 0, 19, by decide, by decide, ⟨4, by decide⟩, Or.inr (Or.inr ⟨0, by decide⟩)⟩
private theorem exists_388 :
    ∃ x y z w : ℕ, 388 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨13, 1, 13, 7, by decide, by decide, ⟨9, by decide⟩, Or.inr (Or.inl ⟨1, by decide⟩)⟩
private theorem exists_389 :
    ∃ x y z w : ℕ, 389 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 7, 12, 14, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_390 :
    ∃ x y z w : ℕ, 390 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 5, 2, 19, by decide, by decide, ⟨5, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_391 :
    ∃ x y z w : ℕ, 391 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨1, 10, 1, 17, by decide, by decide, ⟨6, by decide⟩, Or.inr (Or.inr ⟨1, by decide⟩)⟩
private theorem exists_392 :
    ∃ x y z w : ℕ, 392 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 18, 2, 8, by decide, by decide, ⟨8, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_393 :
    ∃ x y z w : ℕ, 393 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 4, 7, 18, by decide, by decide, ⟨7, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_394 :
    ∃ x y z w : ℕ, 394 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 12, 9, 13, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_395 :
    ∃ x y z w : ℕ, 395 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 5, 17, 9, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_396 :
    ∃ x y z w : ℕ, 396 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 10, 14, 10, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_397 :
    ∃ x y z w : ℕ, 397 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 3, 8, 18, by decide, by decide, ⟨7, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_398 :
    ∃ x y z w : ℕ, 398 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 2, 15, 13, by decide, by decide, ⟨9, by decide⟩, Or.inl ⟨0, by decide⟩⟩
private theorem exists_399 :
    ∃ x y z w : ℕ, 399 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨2, 3, 5, 19, by decide, by decide, ⟨6, by decide⟩, Or.inl ⟨2, by decide⟩⟩
private theorem exists_400 :
    ∃ x y z w : ℕ, 400 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  refine ⟨0, 0, 20, 0, by decide, by decide, ⟨10, by decide⟩, Or.inl ⟨0, by decide⟩⟩

private theorem exists_block_251_270 (n : ℕ) (hlo : 251 ≤ n) (hhi : n ≤ 270) (hpos : 0 < n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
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
private theorem exists_block_271_290 (n : ℕ) (hlo : 271 ≤ n) (hhi : n ≤ 290) (hpos : 0 < n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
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
private theorem exists_block_291_310 (n : ℕ) (hlo : 291 ≤ n) (hhi : n ≤ 310) (hpos : 0 < n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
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
private theorem exists_block_311_330 (n : ℕ) (hlo : 311 ≤ n) (hhi : n ≤ 330) (hpos : 0 < n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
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
private theorem exists_block_331_350 (n : ℕ) (hlo : 331 ≤ n) (hhi : n ≤ 350) (hpos : 0 < n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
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
private theorem exists_block_351_370 (n : ℕ) (hlo : 351 ≤ n) (hhi : n ≤ 370) (hpos : 0 < n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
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
private theorem exists_block_371_390 (n : ℕ) (hlo : 371 ≤ n) (hhi : n ≤ 390) (hpos : 0 < n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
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
private theorem exists_block_391_400 (n : ℕ) (hlo : 391 ≤ n) (hhi : n ≤ 400) (hpos : 0 < n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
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

private theorem exists_of_range (n : ℕ) (hn : 250 < n) (hN : n ≤ 400) (hpos : 0 < n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧ IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z) := by
  have hlo : 251 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 400 := hN
  rcases Nat.lt_or_ge n 271 with hcut271 | hcut271
  · exact exists_block_251_270 n hlo (Nat.lt_succ_iff.mp hcut271) hpos
  rcases Nat.lt_or_ge n 291 with hcut291 | hcut291
  · exact exists_block_271_290 n hcut271 (Nat.lt_succ_iff.mp hcut291) hpos
  rcases Nat.lt_or_ge n 311 with hcut311 | hcut311
  · exact exists_block_291_310 n hcut291 (Nat.lt_succ_iff.mp hcut311) hpos
  rcases Nat.lt_or_ge n 331 with hcut331 | hcut331
  · exact exists_block_311_330 n hcut311 (Nat.lt_succ_iff.mp hcut331) hpos
  rcases Nat.lt_or_ge n 351 with hcut351 | hcut351
  · exact exists_block_331_350 n hcut331 (Nat.lt_succ_iff.mp hcut351) hpos
  rcases Nat.lt_or_ge n 371 with hcut371 | hcut371
  · exact exists_block_351_370 n hcut351 (Nat.lt_succ_iff.mp hcut371) hpos
  rcases Nat.lt_or_ge n 391 with hcut391 | hcut391
  · exact exists_block_371_390 n hcut371 (Nat.lt_succ_iff.mp hcut391) hpos
  exact exists_block_391_400 n hcut391 hhi hpos

def H1 : Prop :=
  ∀ n : ℕ, 250 < n → n ≤ 400 → 0 < n →
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z)

def H2 : Prop :=
  ∀ n : ℕ, 400 < n → 0 < n →
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ 0 < x + 3 * y + 5 * z ∧
      IsSquare (x + 3 * y + 5 * z) ∧ (IsSquare (2 * x) ∨ IsSquare y ∨ IsSquare z)

theorem H1_holds : H1 := by
  intro n hn hN hpos
  exact exists_of_range n hn hN hpos

theorem main : H1 → H2 → OMA.R_oeis_a300751_R1.H2 := by
  intro h1 h2 n hn hpos
  rcases Nat.lt_or_ge 400 n with h | h
  · exact h2 n h hpos
  · exact h1 n hn h hpos

end OMA.R_oeis_a300751_R1_H2_R1

