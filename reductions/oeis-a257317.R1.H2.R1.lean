import OMAReductions.R_oeis_a257317_R1
import Mathlib

open OMA.S_oeis_a257317

/-
  Every n with 300 < n ≤ 450 is a sum of two distinct elements of S, one of them
  even. The leftover is the same claim for every n > 450.
-/

namespace OMA.R_oeis_a257317_R1_H2_R1

private theorem prime_5 : Nat.Prime 5 := by norm_num
private theorem prime_7 : Nat.Prime 7 := by norm_num
private theorem prime_11 : Nat.Prime 11 := by norm_num
private theorem prime_13 : Nat.Prime 13 := by norm_num
private theorem prime_17 : Nat.Prime 17 := by norm_num
private theorem prime_19 : Nat.Prime 19 := by norm_num
private theorem prime_29 : Nat.Prime 29 := by norm_num
private theorem prime_31 : Nat.Prime 31 := by norm_num
private theorem prime_41 : Nat.Prime 41 := by norm_num
private theorem prime_43 : Nat.Prime 43 := by norm_num
private theorem prime_59 : Nat.Prime 59 := by norm_num
private theorem prime_61 : Nat.Prime 61 := by norm_num
private theorem prime_71 : Nat.Prime 71 := by norm_num
private theorem prime_73 : Nat.Prime 73 := by norm_num
private theorem prime_101 : Nat.Prime 101 := by norm_num
private theorem prime_103 : Nat.Prime 103 := by norm_num
private theorem prime_107 : Nat.Prime 107 := by norm_num
private theorem prime_109 : Nat.Prime 109 := by norm_num
private theorem prime_137 : Nat.Prime 137 := by norm_num
private theorem prime_139 : Nat.Prime 139 := by norm_num
private theorem prime_149 : Nat.Prime 149 := by norm_num
private theorem prime_151 : Nat.Prime 151 := by norm_num
private theorem prime_179 : Nat.Prime 179 := by norm_num
private theorem prime_181 : Nat.Prime 181 := by norm_num
private theorem prime_191 : Nat.Prime 191 := by norm_num
private theorem prime_193 : Nat.Prime 193 := by norm_num
private theorem prime_197 : Nat.Prime 197 := by norm_num
private theorem prime_199 : Nat.Prime 199 := by norm_num
private theorem prime_239 : Nat.Prime 239 := by norm_num
private theorem prime_241 : Nat.Prime 241 := by norm_num
private theorem prime_269 : Nat.Prime 269 := by norm_num
private theorem prime_271 : Nat.Prime 271 := by norm_num
private theorem prime_311 : Nat.Prime 311 := by norm_num
private theorem prime_313 : Nat.Prime 313 := by norm_num
private theorem prime_431 : Nat.Prime 431 := by norm_num
private theorem prime_433 : Nat.Prime 433 := by norm_num
private theorem prime_2591 : Nat.Prime 2591 := by norm_num
private theorem prime_2593 : Nat.Prime 2593 := by norm_num
private theorem prime_2657 : Nat.Prime 2657 := by norm_num
private theorem prime_2659 : Nat.Prime 2659 := by norm_num
private theorem prime_2687 : Nat.Prime 2687 := by norm_num
private theorem prime_2689 : Nat.Prime 2689 := by norm_num
private theorem prime_2711 : Nat.Prime 2711 := by norm_num
private theorem prime_2713 : Nat.Prime 2713 := by norm_num
private theorem prime_2729 : Nat.Prime 2729 := by norm_num
private theorem prime_2731 : Nat.Prime 2731 := by norm_num
private theorem prime_2789 : Nat.Prime 2789 := by norm_num
private theorem prime_2791 : Nat.Prime 2791 := by norm_num
private theorem prime_2801 : Nat.Prime 2801 := by norm_num
private theorem prime_2803 : Nat.Prime 2803 := by norm_num
private theorem prime_2969 : Nat.Prime 2969 := by norm_num
private theorem prime_2971 : Nat.Prime 2971 := by norm_num
private theorem prime_2999 : Nat.Prime 2999 := by norm_num
private theorem prime_3001 : Nat.Prime 3001 := by norm_num
private theorem prime_3119 : Nat.Prime 3119 := by norm_num
private theorem prime_3121 : Nat.Prime 3121 := by norm_num
private theorem prime_3167 : Nat.Prime 3167 := by norm_num
private theorem prime_3169 : Nat.Prime 3169 := by norm_num
private theorem prime_3251 : Nat.Prime 3251 := by norm_num
private theorem prime_3253 : Nat.Prime 3253 := by norm_num
private theorem prime_3257 : Nat.Prime 3257 := by norm_num
private theorem prime_3259 : Nat.Prime 3259 := by norm_num
private theorem prime_3299 : Nat.Prime 3299 := by norm_num
private theorem prime_3301 : Nat.Prime 3301 := by norm_num
private theorem prime_3329 : Nat.Prime 3329 := by norm_num
private theorem prime_3331 : Nat.Prime 3331 := by norm_num
private theorem prime_3359 : Nat.Prime 3359 := by norm_num
private theorem prime_3361 : Nat.Prime 3361 := by norm_num
private theorem prime_3371 : Nat.Prime 3371 := by norm_num
private theorem prime_3373 : Nat.Prime 3373 := by norm_num
private theorem prime_3389 : Nat.Prime 3389 := by norm_num
private theorem prime_3391 : Nat.Prime 3391 := by norm_num
private theorem prime_3461 : Nat.Prime 3461 := by norm_num
private theorem prime_3463 : Nat.Prime 3463 := by norm_num
private theorem prime_3467 : Nat.Prime 3467 := by norm_num
private theorem prime_3469 : Nat.Prime 3469 := by norm_num
private theorem prime_3527 : Nat.Prime 3527 := by norm_num
private theorem prime_3529 : Nat.Prime 3529 := by norm_num
private theorem prime_3539 : Nat.Prime 3539 := by norm_num
private theorem prime_3541 : Nat.Prime 3541 := by norm_num
private theorem prime_3557 : Nat.Prime 3557 := by norm_num
private theorem prime_3559 : Nat.Prime 3559 := by norm_num
private theorem prime_3581 : Nat.Prime 3581 := by norm_num
private theorem prime_3583 : Nat.Prime 3583 := by norm_num
private theorem prime_3671 : Nat.Prime 3671 := by norm_num
private theorem prime_3673 : Nat.Prime 3673 := by norm_num
private theorem prime_3767 : Nat.Prime 3767 := by norm_num
private theorem prime_3769 : Nat.Prime 3769 := by norm_num
private theorem prime_3821 : Nat.Prime 3821 := by norm_num
private theorem prime_3823 : Nat.Prime 3823 := by norm_num
private theorem prime_3851 : Nat.Prime 3851 := by norm_num
private theorem prime_3853 : Nat.Prime 3853 := by norm_num
private theorem prime_3917 : Nat.Prime 3917 := by norm_num
private theorem prime_3919 : Nat.Prime 3919 := by norm_num
private theorem prime_3929 : Nat.Prime 3929 := by norm_num
private theorem prime_3931 : Nat.Prime 3931 := by norm_num
private theorem prime_4001 : Nat.Prime 4001 := by norm_num
private theorem prime_4003 : Nat.Prime 4003 := by norm_num
private theorem prime_4019 : Nat.Prime 4019 := by norm_num
private theorem prime_4021 : Nat.Prime 4021 := by norm_num
private theorem prime_4049 : Nat.Prime 4049 := by norm_num
private theorem prime_4051 : Nat.Prime 4051 := by norm_num

private theorem exists_301 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 301 = a + b := by
  refine ⟨0, 301, ⟨2, prime_5, prime_7, by decide⟩,
    ⟨904, prime_2711, prime_2713, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_302 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 302 = a + b := by
  refine ⟨4, 298, ⟨14, prime_41, prime_43, by decide⟩,
    ⟨896, prime_2687, prime_2689, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_303 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 303 = a + b := by
  refine ⟨0, 303, ⟨2, prime_5, prime_7, by decide⟩,
    ⟨910, prime_2729, prime_2731, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_304 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 304 = a + b := by
  refine ⟨6, 298, ⟨20, prime_59, prime_61, by decide⟩,
    ⟨896, prime_2687, prime_2689, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_305 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 305 = a + b := by
  refine ⟨2, 303, ⟨6, prime_17, prime_19, by decide⟩,
    ⟨910, prime_2729, prime_2731, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_306 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 306 = a + b := by
  refine ⟨8, 298, ⟨24, prime_71, prime_73, by decide⟩,
    ⟨896, prime_2687, prime_2689, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_307 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 307 = a + b := by
  refine ⟨4, 303, ⟨14, prime_41, prime_43, by decide⟩,
    ⟨910, prime_2729, prime_2731, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_308 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 308 = a + b := by
  refine ⟨20, 288, ⟨60, prime_179, prime_181, by decide⟩,
    ⟨864, prime_2591, prime_2593, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_309 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 309 = a + b := by
  refine ⟨6, 303, ⟨20, prime_59, prime_61, by decide⟩,
    ⟨910, prime_2729, prime_2731, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_310 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 310 = a + b := by
  refine ⟨0, 310, ⟨2, prime_5, prime_7, by decide⟩,
    ⟨930, prime_2789, prime_2791, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_311 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 311 = a + b := by
  refine ⟨0, 311, ⟨2, prime_5, prime_7, by decide⟩,
    ⟨934, prime_2801, prime_2803, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_312 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 312 = a + b := by
  refine ⟨2, 310, ⟨6, prime_17, prime_19, by decide⟩,
    ⟨930, prime_2789, prime_2791, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_313 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 313 = a + b := by
  refine ⟨2, 311, ⟨6, prime_17, prime_19, by decide⟩,
    ⟨934, prime_2801, prime_2803, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_314 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 314 = a + b := by
  refine ⟨4, 310, ⟨14, prime_41, prime_43, by decide⟩,
    ⟨930, prime_2789, prime_2791, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_315 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 315 = a + b := by
  refine ⟨4, 311, ⟨14, prime_41, prime_43, by decide⟩,
    ⟨934, prime_2801, prime_2803, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_316 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 316 = a + b := by
  refine ⟨6, 310, ⟨20, prime_59, prime_61, by decide⟩,
    ⟨930, prime_2789, prime_2791, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_317 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 317 = a + b := by
  refine ⟨6, 311, ⟨20, prime_59, prime_61, by decide⟩,
    ⟨934, prime_2801, prime_2803, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_318 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 318 = a + b := by
  refine ⟨8, 310, ⟨24, prime_71, prime_73, by decide⟩,
    ⟨930, prime_2789, prime_2791, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_319 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 319 = a + b := by
  refine ⟨8, 311, ⟨24, prime_71, prime_73, by decide⟩,
    ⟨934, prime_2801, prime_2803, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_320 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 320 = a + b := by
  refine ⟨22, 298, ⟨66, prime_197, prime_199, by decide⟩,
    ⟨896, prime_2687, prime_2689, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_321 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 321 = a + b := by
  refine ⟨11, 310, ⟨34, prime_101, prime_103, by decide⟩,
    ⟨930, prime_2789, prime_2791, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_322 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 322 = a + b := by
  refine ⟨12, 310, ⟨36, prime_107, prime_109, by decide⟩,
    ⟨930, prime_2789, prime_2791, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_323 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 323 = a + b := by
  refine ⟨12, 311, ⟨36, prime_107, prime_109, by decide⟩,
    ⟨934, prime_2801, prime_2803, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_324 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 324 = a + b := by
  refine ⟨26, 298, ⟨80, prime_239, prime_241, by decide⟩,
    ⟨896, prime_2687, prime_2689, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_325 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 325 = a + b := by
  refine ⟨15, 310, ⟨46, prime_137, prime_139, by decide⟩,
    ⟨930, prime_2789, prime_2791, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_326 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 326 = a + b := by
  refine ⟨16, 310, ⟨50, prime_149, prime_151, by decide⟩,
    ⟨930, prime_2789, prime_2791, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_327 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 327 = a + b := by
  refine ⟨16, 311, ⟨50, prime_149, prime_151, by decide⟩,
    ⟨934, prime_2801, prime_2803, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_328 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 328 = a + b := by
  refine ⟨30, 298, ⟨90, prime_269, prime_271, by decide⟩,
    ⟨896, prime_2687, prime_2689, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_329 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 329 = a + b := by
  refine ⟨26, 303, ⟨80, prime_239, prime_241, by decide⟩,
    ⟨910, prime_2729, prime_2731, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_330 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 330 = a + b := by
  refine ⟨0, 330, ⟨2, prime_5, prime_7, by decide⟩,
    ⟨990, prime_2969, prime_2971, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_331 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 331 = a + b := by
  refine ⟨1, 330, ⟨4, prime_11, prime_13, by decide⟩,
    ⟨990, prime_2969, prime_2971, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_332 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 332 = a + b := by
  refine ⟨2, 330, ⟨6, prime_17, prime_19, by decide⟩,
    ⟨990, prime_2969, prime_2971, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_333 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 333 = a + b := by
  refine ⟨0, 333, ⟨2, prime_5, prime_7, by decide⟩,
    ⟨1000, prime_2999, prime_3001, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_334 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 334 = a + b := by
  refine ⟨4, 330, ⟨14, prime_41, prime_43, by decide⟩,
    ⟨990, prime_2969, prime_2971, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_335 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 335 = a + b := by
  refine ⟨2, 333, ⟨6, prime_17, prime_19, by decide⟩,
    ⟨1000, prime_2999, prime_3001, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_336 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 336 = a + b := by
  refine ⟨6, 330, ⟨20, prime_59, prime_61, by decide⟩,
    ⟨990, prime_2969, prime_2971, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_337 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 337 = a + b := by
  refine ⟨4, 333, ⟨14, prime_41, prime_43, by decide⟩,
    ⟨1000, prime_2999, prime_3001, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_338 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 338 = a + b := by
  refine ⟨8, 330, ⟨24, prime_71, prime_73, by decide⟩,
    ⟨990, prime_2969, prime_2971, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_339 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 339 = a + b := by
  refine ⟨6, 333, ⟨20, prime_59, prime_61, by decide⟩,
    ⟨1000, prime_2999, prime_3001, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_340 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 340 = a + b := by
  refine ⟨30, 310, ⟨90, prime_269, prime_271, by decide⟩,
    ⟨930, prime_2789, prime_2791, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_341 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 341 = a + b := by
  refine ⟨8, 333, ⟨24, prime_71, prime_73, by decide⟩,
    ⟨1000, prime_2999, prime_3001, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_342 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 342 = a + b := by
  refine ⟨12, 330, ⟨36, prime_107, prime_109, by decide⟩,
    ⟨990, prime_2969, prime_2971, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_343 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 343 = a + b := by
  refine ⟨48, 295, ⟨144, prime_431, prime_433, by decide⟩,
    ⟨886, prime_2657, prime_2659, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_344 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 344 = a + b := by
  refine ⟨34, 310, ⟨104, prime_311, prime_313, by decide⟩,
    ⟨930, prime_2789, prime_2791, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_345 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 345 = a + b := by
  refine ⟨12, 333, ⟨36, prime_107, prime_109, by decide⟩,
    ⟨1000, prime_2999, prime_3001, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_346 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 346 = a + b := by
  refine ⟨0, 346, ⟨2, prime_5, prime_7, by decide⟩,
    ⟨1040, prime_3119, prime_3121, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_347 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 347 = a + b := by
  refine ⟨1, 346, ⟨4, prime_11, prime_13, by decide⟩,
    ⟨1040, prime_3119, prime_3121, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_348 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 348 = a + b := by
  refine ⟨2, 346, ⟨6, prime_17, prime_19, by decide⟩,
    ⟨1040, prime_3119, prime_3121, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_349 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 349 = a + b := by
  refine ⟨3, 346, ⟨10, prime_29, prime_31, by decide⟩,
    ⟨1040, prime_3119, prime_3121, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_350 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 350 = a + b := by
  refine ⟨4, 346, ⟨14, prime_41, prime_43, by decide⟩,
    ⟨1040, prime_3119, prime_3121, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_351 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 351 = a + b := by
  refine ⟨21, 330, ⟨64, prime_191, prime_193, by decide⟩,
    ⟨990, prime_2969, prime_2971, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_352 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 352 = a + b := by
  refine ⟨0, 352, ⟨2, prime_5, prime_7, by decide⟩,
    ⟨1056, prime_3167, prime_3169, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_353 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 353 = a + b := by
  refine ⟨1, 352, ⟨4, prime_11, prime_13, by decide⟩,
    ⟨1056, prime_3167, prime_3169, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_354 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 354 = a + b := by
  refine ⟨2, 352, ⟨6, prime_17, prime_19, by decide⟩,
    ⟨1056, prime_3167, prime_3169, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_355 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 355 = a + b := by
  refine ⟨3, 352, ⟨10, prime_29, prime_31, by decide⟩,
    ⟨1056, prime_3167, prime_3169, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_356 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 356 = a + b := by
  refine ⟨4, 352, ⟨14, prime_41, prime_43, by decide⟩,
    ⟨1056, prime_3167, prime_3169, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_357 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 357 = a + b := by
  refine ⟨11, 346, ⟨34, prime_101, prime_103, by decide⟩,
    ⟨1040, prime_3119, prime_3121, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_358 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 358 = a + b := by
  refine ⟨6, 352, ⟨20, prime_59, prime_61, by decide⟩,
    ⟨1056, prime_3167, prime_3169, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_359 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 359 = a + b := by
  refine ⟨26, 333, ⟨80, prime_239, prime_241, by decide⟩,
    ⟨1000, prime_2999, prime_3001, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_360 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 360 = a + b := by
  refine ⟨8, 352, ⟨24, prime_71, prime_73, by decide⟩,
    ⟨1056, prime_3167, prime_3169, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_361 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 361 = a + b := by
  refine ⟨0, 361, ⟨2, prime_5, prime_7, by decide⟩,
    ⟨1084, prime_3251, prime_3253, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_362 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 362 = a + b := by
  refine ⟨0, 362, ⟨2, prime_5, prime_7, by decide⟩,
    ⟨1086, prime_3257, prime_3259, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_363 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 363 = a + b := by
  refine ⟨1, 362, ⟨4, prime_11, prime_13, by decide⟩,
    ⟨1086, prime_3257, prime_3259, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_364 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 364 = a + b := by
  refine ⟨2, 362, ⟨6, prime_17, prime_19, by decide⟩,
    ⟨1086, prime_3257, prime_3259, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_365 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 365 = a + b := by
  refine ⟨3, 362, ⟨10, prime_29, prime_31, by decide⟩,
    ⟨1086, prime_3257, prime_3259, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_366 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 366 = a + b := by
  refine ⟨0, 366, ⟨2, prime_5, prime_7, by decide⟩,
    ⟨1100, prime_3299, prime_3301, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_367 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 367 = a + b := by
  refine ⟨1, 366, ⟨4, prime_11, prime_13, by decide⟩,
    ⟨1100, prime_3299, prime_3301, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_368 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 368 = a + b := by
  refine ⟨2, 366, ⟨6, prime_17, prime_19, by decide⟩,
    ⟨1100, prime_3299, prime_3301, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_369 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 369 = a + b := by
  refine ⟨3, 366, ⟨10, prime_29, prime_31, by decide⟩,
    ⟨1100, prime_3299, prime_3301, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_370 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 370 = a + b := by
  refine ⟨0, 370, ⟨2, prime_5, prime_7, by decide⟩,
    ⟨1110, prime_3329, prime_3331, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_371 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 371 = a + b := by
  refine ⟨1, 370, ⟨4, prime_11, prime_13, by decide⟩,
    ⟨1110, prime_3329, prime_3331, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_372 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 372 = a + b := by
  refine ⟨2, 370, ⟨6, prime_17, prime_19, by decide⟩,
    ⟨1110, prime_3329, prime_3331, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_373 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 373 = a + b := by
  refine ⟨0, 373, ⟨2, prime_5, prime_7, by decide⟩,
    ⟨1120, prime_3359, prime_3361, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_374 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 374 = a + b := by
  refine ⟨0, 374, ⟨2, prime_5, prime_7, by decide⟩,
    ⟨1124, prime_3371, prime_3373, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_375 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 375 = a + b := by
  refine ⟨1, 374, ⟨4, prime_11, prime_13, by decide⟩,
    ⟨1124, prime_3371, prime_3373, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_376 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 376 = a + b := by
  refine ⟨0, 376, ⟨2, prime_5, prime_7, by decide⟩,
    ⟨1130, prime_3389, prime_3391, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_377 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 377 = a + b := by
  refine ⟨1, 376, ⟨4, prime_11, prime_13, by decide⟩,
    ⟨1130, prime_3389, prime_3391, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_378 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 378 = a + b := by
  refine ⟨2, 376, ⟨6, prime_17, prime_19, by decide⟩,
    ⟨1130, prime_3389, prime_3391, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_379 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 379 = a + b := by
  refine ⟨3, 376, ⟨10, prime_29, prime_31, by decide⟩,
    ⟨1130, prime_3389, prime_3391, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_380 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 380 = a + b := by
  refine ⟨4, 376, ⟨14, prime_41, prime_43, by decide⟩,
    ⟨1130, prime_3389, prime_3391, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_381 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 381 = a + b := by
  refine ⟨8, 373, ⟨24, prime_71, prime_73, by decide⟩,
    ⟨1120, prime_3359, prime_3361, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_382 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 382 = a + b := by
  refine ⟨6, 376, ⟨20, prime_59, prime_61, by decide⟩,
    ⟨1130, prime_3389, prime_3391, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_383 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 383 = a + b := by
  refine ⟨21, 362, ⟨64, prime_191, prime_193, by decide⟩,
    ⟨1086, prime_3257, prime_3259, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_384 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 384 = a + b := by
  refine ⟨0, 384, ⟨2, prime_5, prime_7, by decide⟩,
    ⟨1154, prime_3461, prime_3463, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_385 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 385 = a + b := by
  refine ⟨0, 385, ⟨2, prime_5, prime_7, by decide⟩,
    ⟨1156, prime_3467, prime_3469, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_386 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 386 = a + b := by
  refine ⟨2, 384, ⟨6, prime_17, prime_19, by decide⟩,
    ⟨1154, prime_3461, prime_3463, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_387 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 387 = a + b := by
  refine ⟨2, 385, ⟨6, prime_17, prime_19, by decide⟩,
    ⟨1156, prime_3467, prime_3469, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_388 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 388 = a + b := by
  refine ⟨4, 384, ⟨14, prime_41, prime_43, by decide⟩,
    ⟨1154, prime_3461, prime_3463, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_389 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 389 = a + b := by
  refine ⟨4, 385, ⟨14, prime_41, prime_43, by decide⟩,
    ⟨1156, prime_3467, prime_3469, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_390 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 390 = a + b := by
  refine ⟨6, 384, ⟨20, prime_59, prime_61, by decide⟩,
    ⟨1154, prime_3461, prime_3463, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_391 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 391 = a + b := by
  refine ⟨6, 385, ⟨20, prime_59, prime_61, by decide⟩,
    ⟨1156, prime_3467, prime_3469, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_392 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 392 = a + b := by
  refine ⟨0, 392, ⟨2, prime_5, prime_7, by decide⟩,
    ⟨1176, prime_3527, prime_3529, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_393 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 393 = a + b := by
  refine ⟨0, 393, ⟨2, prime_5, prime_7, by decide⟩,
    ⟨1180, prime_3539, prime_3541, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_394 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 394 = a + b := by
  refine ⟨2, 392, ⟨6, prime_17, prime_19, by decide⟩,
    ⟨1176, prime_3527, prime_3529, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_395 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 395 = a + b := by
  refine ⟨0, 395, ⟨2, prime_5, prime_7, by decide⟩,
    ⟨1186, prime_3557, prime_3559, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_396 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 396 = a + b := by
  refine ⟨4, 392, ⟨14, prime_41, prime_43, by decide⟩,
    ⟨1176, prime_3527, prime_3529, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_397 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 397 = a + b := by
  refine ⟨2, 395, ⟨6, prime_17, prime_19, by decide⟩,
    ⟨1186, prime_3557, prime_3559, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_398 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 398 = a + b := by
  refine ⟨0, 398, ⟨2, prime_5, prime_7, by decide⟩,
    ⟨1194, prime_3581, prime_3583, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_399 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 399 = a + b := by
  refine ⟨1, 398, ⟨4, prime_11, prime_13, by decide⟩,
    ⟨1194, prime_3581, prime_3583, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_400 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 400 = a + b := by
  refine ⟨2, 398, ⟨6, prime_17, prime_19, by decide⟩,
    ⟨1194, prime_3581, prime_3583, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_401 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 401 = a + b := by
  refine ⟨3, 398, ⟨10, prime_29, prime_31, by decide⟩,
    ⟨1194, prime_3581, prime_3583, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_402 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 402 = a + b := by
  refine ⟨4, 398, ⟨14, prime_41, prime_43, by decide⟩,
    ⟨1194, prime_3581, prime_3583, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_403 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 403 = a + b := by
  refine ⟨8, 395, ⟨24, prime_71, prime_73, by decide⟩,
    ⟨1186, prime_3557, prime_3559, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_404 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 404 = a + b := by
  refine ⟨6, 398, ⟨20, prime_59, prime_61, by decide⟩,
    ⟨1194, prime_3581, prime_3583, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_405 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 405 = a + b := by
  refine ⟨12, 393, ⟨36, prime_107, prime_109, by decide⟩,
    ⟨1180, prime_3539, prime_3541, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_406 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 406 = a + b := by
  refine ⟨8, 398, ⟨24, prime_71, prime_73, by decide⟩,
    ⟨1194, prime_3581, prime_3583, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_407 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 407 = a + b := by
  refine ⟨12, 395, ⟨36, prime_107, prime_109, by decide⟩,
    ⟨1186, prime_3557, prime_3559, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_408 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 408 = a + b := by
  refine ⟨0, 408, ⟨2, prime_5, prime_7, by decide⟩,
    ⟨1224, prime_3671, prime_3673, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_409 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 409 = a + b := by
  refine ⟨1, 408, ⟨4, prime_11, prime_13, by decide⟩,
    ⟨1224, prime_3671, prime_3673, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_410 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 410 = a + b := by
  refine ⟨2, 408, ⟨6, prime_17, prime_19, by decide⟩,
    ⟨1224, prime_3671, prime_3673, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_411 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 411 = a + b := by
  refine ⟨3, 408, ⟨10, prime_29, prime_31, by decide⟩,
    ⟨1224, prime_3671, prime_3673, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_412 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 412 = a + b := by
  refine ⟨4, 408, ⟨14, prime_41, prime_43, by decide⟩,
    ⟨1224, prime_3671, prime_3673, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_413 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 413 = a + b := by
  refine ⟨15, 398, ⟨46, prime_137, prime_139, by decide⟩,
    ⟨1194, prime_3581, prime_3583, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_414 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 414 = a + b := by
  refine ⟨6, 408, ⟨20, prime_59, prime_61, by decide⟩,
    ⟨1224, prime_3671, prime_3673, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_415 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 415 = a + b := by
  refine ⟨20, 395, ⟨60, prime_179, prime_181, by decide⟩,
    ⟨1186, prime_3557, prime_3559, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_416 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 416 = a + b := by
  refine ⟨8, 408, ⟨24, prime_71, prime_73, by decide⟩,
    ⟨1224, prime_3671, prime_3673, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_417 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 417 = a + b := by
  refine ⟨22, 395, ⟨66, prime_197, prime_199, by decide⟩,
    ⟨1186, prime_3557, prime_3559, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_418 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 418 = a + b := by
  refine ⟨0, 418, ⟨2, prime_5, prime_7, by decide⟩,
    ⟨1256, prime_3767, prime_3769, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_419 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 419 = a + b := by
  refine ⟨1, 418, ⟨4, prime_11, prime_13, by decide⟩,
    ⟨1256, prime_3767, prime_3769, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_420 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 420 = a + b := by
  refine ⟨2, 418, ⟨6, prime_17, prime_19, by decide⟩,
    ⟨1256, prime_3767, prime_3769, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_421 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 421 = a + b := by
  refine ⟨3, 418, ⟨10, prime_29, prime_31, by decide⟩,
    ⟨1256, prime_3767, prime_3769, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_422 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 422 = a + b := by
  refine ⟨4, 418, ⟨14, prime_41, prime_43, by decide⟩,
    ⟨1256, prime_3767, prime_3769, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_423 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 423 = a + b := by
  refine ⟨15, 408, ⟨46, prime_137, prime_139, by decide⟩,
    ⟨1224, prime_3671, prime_3673, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_424 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 424 = a + b := by
  refine ⟨0, 424, ⟨2, prime_5, prime_7, by decide⟩,
    ⟨1274, prime_3821, prime_3823, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_425 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 425 = a + b := by
  refine ⟨1, 424, ⟨4, prime_11, prime_13, by decide⟩,
    ⟨1274, prime_3821, prime_3823, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_426 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 426 = a + b := by
  refine ⟨2, 424, ⟨6, prime_17, prime_19, by decide⟩,
    ⟨1274, prime_3821, prime_3823, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_427 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 427 = a + b := by
  refine ⟨3, 424, ⟨10, prime_29, prime_31, by decide⟩,
    ⟨1274, prime_3821, prime_3823, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_428 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 428 = a + b := by
  refine ⟨0, 428, ⟨2, prime_5, prime_7, by decide⟩,
    ⟨1284, prime_3851, prime_3853, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_429 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 429 = a + b := by
  refine ⟨1, 428, ⟨4, prime_11, prime_13, by decide⟩,
    ⟨1284, prime_3851, prime_3853, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_430 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 430 = a + b := by
  refine ⟨2, 428, ⟨6, prime_17, prime_19, by decide⟩,
    ⟨1284, prime_3851, prime_3853, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_431 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 431 = a + b := by
  refine ⟨3, 428, ⟨10, prime_29, prime_31, by decide⟩,
    ⟨1284, prime_3851, prime_3853, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_432 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 432 = a + b := by
  refine ⟨4, 428, ⟨14, prime_41, prime_43, by decide⟩,
    ⟨1284, prime_3851, prime_3853, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_433 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 433 = a + b := by
  refine ⟨15, 418, ⟨46, prime_137, prime_139, by decide⟩,
    ⟨1256, prime_3767, prime_3769, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_434 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 434 = a + b := by
  refine ⟨6, 428, ⟨20, prime_59, prime_61, by decide⟩,
    ⟨1284, prime_3851, prime_3853, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_435 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 435 = a + b := by
  refine ⟨0, 435, ⟨2, prime_5, prime_7, by decide⟩,
    ⟨1306, prime_3917, prime_3919, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_436 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 436 = a + b := by
  refine ⟨0, 436, ⟨2, prime_5, prime_7, by decide⟩,
    ⟨1310, prime_3929, prime_3931, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_437 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 437 = a + b := by
  refine ⟨1, 436, ⟨4, prime_11, prime_13, by decide⟩,
    ⟨1310, prime_3929, prime_3931, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_438 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 438 = a + b := by
  refine ⟨2, 436, ⟨6, prime_17, prime_19, by decide⟩,
    ⟨1310, prime_3929, prime_3931, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_439 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 439 = a + b := by
  refine ⟨3, 436, ⟨10, prime_29, prime_31, by decide⟩,
    ⟨1310, prime_3929, prime_3931, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_440 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 440 = a + b := by
  refine ⟨4, 436, ⟨14, prime_41, prime_43, by decide⟩,
    ⟨1310, prime_3929, prime_3931, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_441 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 441 = a + b := by
  refine ⟨6, 435, ⟨20, prime_59, prime_61, by decide⟩,
    ⟨1306, prime_3917, prime_3919, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_442 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 442 = a + b := by
  refine ⟨6, 436, ⟨20, prime_59, prime_61, by decide⟩,
    ⟨1310, prime_3929, prime_3931, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_443 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 443 = a + b := by
  refine ⟨8, 435, ⟨24, prime_71, prime_73, by decide⟩,
    ⟨1306, prime_3917, prime_3919, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_444 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 444 = a + b := by
  refine ⟨0, 444, ⟨2, prime_5, prime_7, by decide⟩,
    ⟨1334, prime_4001, prime_4003, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_445 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 445 = a + b := by
  refine ⟨1, 444, ⟨4, prime_11, prime_13, by decide⟩,
    ⟨1334, prime_4001, prime_4003, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_446 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 446 = a + b := by
  refine ⟨0, 446, ⟨2, prime_5, prime_7, by decide⟩,
    ⟨1340, prime_4019, prime_4021, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_447 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 447 = a + b := by
  refine ⟨1, 446, ⟨4, prime_11, prime_13, by decide⟩,
    ⟨1340, prime_4019, prime_4021, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_448 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 448 = a + b := by
  refine ⟨2, 446, ⟨6, prime_17, prime_19, by decide⟩,
    ⟨1340, prime_4019, prime_4021, by decide⟩, by decide, Or.inl (by decide), by decide⟩
private theorem exists_449 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 449 = a + b := by
  refine ⟨3, 446, ⟨10, prime_29, prime_31, by decide⟩,
    ⟨1340, prime_4019, prime_4021, by decide⟩, by decide, Or.inr (by decide), by decide⟩
private theorem exists_450 :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ 450 = a + b := by
  refine ⟨0, 450, ⟨2, prime_5, prime_7, by decide⟩,
    ⟨1350, prime_4049, prime_4051, by decide⟩, by decide, Or.inl (by decide), by decide⟩

private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) (hpos : 0 < n) :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ n = a + b := by
  interval_cases n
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
private theorem exists_block_321_340 (n : ℕ) (hlo : 321 ≤ n) (hhi : n ≤ 340) (hpos : 0 < n) :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ n = a + b := by
  interval_cases n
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
private theorem exists_block_341_360 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 360) (hpos : 0 < n) :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ n = a + b := by
  interval_cases n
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
private theorem exists_block_361_380 (n : ℕ) (hlo : 361 ≤ n) (hhi : n ≤ 380) (hpos : 0 < n) :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ n = a + b := by
  interval_cases n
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
private theorem exists_block_381_400 (n : ℕ) (hlo : 381 ≤ n) (hhi : n ≤ 400) (hpos : 0 < n) :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ n = a + b := by
  interval_cases n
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
private theorem exists_block_401_420 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 420) (hpos : 0 < n) :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ n = a + b := by
  interval_cases n
  · exact exists_401
  · exact exists_402
  · exact exists_403
  · exact exists_404
  · exact exists_405
  · exact exists_406
  · exact exists_407
  · exact exists_408
  · exact exists_409
  · exact exists_410
  · exact exists_411
  · exact exists_412
  · exact exists_413
  · exact exists_414
  · exact exists_415
  · exact exists_416
  · exact exists_417
  · exact exists_418
  · exact exists_419
  · exact exists_420
private theorem exists_block_421_440 (n : ℕ) (hlo : 421 ≤ n) (hhi : n ≤ 440) (hpos : 0 < n) :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ n = a + b := by
  interval_cases n
  · exact exists_421
  · exact exists_422
  · exact exists_423
  · exact exists_424
  · exact exists_425
  · exact exists_426
  · exact exists_427
  · exact exists_428
  · exact exists_429
  · exact exists_430
  · exact exists_431
  · exact exists_432
  · exact exists_433
  · exact exists_434
  · exact exists_435
  · exact exists_436
  · exact exists_437
  · exact exists_438
  · exact exists_439
  · exact exists_440
private theorem exists_block_441_450 (n : ℕ) (hlo : 441 ≤ n) (hhi : n ≤ 450) (hpos : 0 < n) :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ n = a + b := by
  interval_cases n
  · exact exists_441
  · exact exists_442
  · exact exists_443
  · exact exists_444
  · exact exists_445
  · exact exists_446
  · exact exists_447
  · exact exists_448
  · exact exists_449
  · exact exists_450

private theorem exists_of_range (n : ℕ) (hn : 300 < n) (hN : n ≤ 450) (hpos : 0 < n) :
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ n = a + b := by
  have hlo : 301 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 450 := hN
  rcases Nat.lt_or_ge n 321 with hcut321 | hcut321
  · exact exists_block_301_320 n hlo (Nat.lt_succ_iff.mp hcut321) hpos
  rcases Nat.lt_or_ge n 341 with hcut341 | hcut341
  · exact exists_block_321_340 n hcut321 (Nat.lt_succ_iff.mp hcut341) hpos
  rcases Nat.lt_or_ge n 361 with hcut361 | hcut361
  · exact exists_block_341_360 n hcut341 (Nat.lt_succ_iff.mp hcut361) hpos
  rcases Nat.lt_or_ge n 381 with hcut381 | hcut381
  · exact exists_block_361_380 n hcut361 (Nat.lt_succ_iff.mp hcut381) hpos
  rcases Nat.lt_or_ge n 401 with hcut401 | hcut401
  · exact exists_block_381_400 n hcut381 (Nat.lt_succ_iff.mp hcut401) hpos
  rcases Nat.lt_or_ge n 421 with hcut421 | hcut421
  · exact exists_block_401_420 n hcut401 (Nat.lt_succ_iff.mp hcut421) hpos
  rcases Nat.lt_or_ge n 441 with hcut441 | hcut441
  · exact exists_block_421_440 n hcut421 (Nat.lt_succ_iff.mp hcut441) hpos
  exact exists_block_441_450 n hcut441 hhi hpos

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 450 → 0 < n →
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ n = a + b

def H2 : Prop :=
  ∀ n : ℕ, 450 < n → 0 < n →
    ∃ a b : ℕ, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (Even a ∨ Even b) ∧ n = a + b

theorem H1_holds : H1 := by
  intro n hn hN hpos
  exact exists_of_range n hn hN hpos

theorem main : H1 → H2 → OMA.R_oeis_a257317_R1.H2 := by
  intro h1 h2 n hn hpos
  rcases Nat.lt_or_ge 450 n with h | h
  · exact h2 n h hpos
  · exact h1 n hn h hpos

end OMA.R_oeis_a257317_R1_H2_R1

