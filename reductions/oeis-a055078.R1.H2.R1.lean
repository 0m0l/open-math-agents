import OMAReductions.R_oeis_a055078_R1
import Mathlib

/-
  Every n with 300 < n ≤ 450 is a sum of at most 4 terms (p^2-1)/24 with p ≥ 5 prime, by explicit lists.
  The leftover is every n > 450.
-/

namespace OMA.R_oeis_a055078_R1_H2_R1

private theorem exists_301 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 301 :=
  by exact ⟨[5, 31, 79], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_302 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 302 :=
  by exact ⟨[19, 83], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_303 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 303 :=
  by exact ⟨[5, 19, 83], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_304 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 304 :=
  by exact ⟨[53, 67], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_305 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 305 :=
  by exact ⟨[5, 53, 67], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_306 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 306 :=
  by exact ⟨[7, 53, 67], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_307 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 307 :=
  by exact ⟨[11, 19, 83], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_308 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 308 :=
  by exact ⟨[5, 11, 19, 83], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_309 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 309 :=
  by exact ⟨[23, 83], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_310 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 310 :=
  by exact ⟨[61, 61], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_311 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 311 :=
  by exact ⟨[5, 61, 61], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_312 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 312 :=
  by exact ⟨[7, 61, 61], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_313 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 313 :=
  by exact ⟨[5, 7, 61, 61], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_314 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 314 :=
  by exact ⟨[47, 73], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_315 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 315 :=
  by exact ⟨[5, 47, 73], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_316 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 316 :=
  by exact ⟨[7, 47, 73], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_317 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 317 :=
  by exact ⟨[37, 79], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_318 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 318 :=
  by exact ⟨[5, 37, 79], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_319 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 319 :=
  by exact ⟨[7, 37, 79], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_320 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 320 :=
  by exact ⟨[31, 41, 71], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_321 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 321 :=
  by exact ⟨[13, 47, 73], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_322 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 322 :=
  by exact ⟨[29, 83], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_323 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 323 :=
  by exact ⟨[5, 29, 83], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_324 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 324 :=
  by exact ⟨[7, 29, 83], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_325 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 325 :=
  by exact ⟨[19, 61, 61], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_326 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 326 :=
  by exact ⟨[17, 47, 73], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_327 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 327 :=
  by exact ⟨[31, 83], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_328 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 328 :=
  by exact ⟨[5, 31, 83], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_329 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 329 :=
  by exact ⟨[7, 31, 83], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_330 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 330 :=
  by exact ⟨[89], by norm_num, by simp; norm_num, by norm_num⟩
private theorem exists_331 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 331 :=
  by exact ⟨[5, 89], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_332 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 332 :=
  by exact ⟨[7, 89], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_333 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 333 :=
  by exact ⟨[5, 7, 89], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_334 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 334 :=
  by exact ⟨[7, 7, 89], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_335 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 335 :=
  by exact ⟨[11, 89], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_336 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 336 :=
  by exact ⟨[5, 11, 89], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_337 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 337 :=
  by exact ⟨[13, 89], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_338 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 338 :=
  by exact ⟨[5, 13, 89], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_339 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 339 :=
  by exact ⟨[53, 73], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_340 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 340 :=
  by exact ⟨[5, 53, 73], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_341 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 341 :=
  by exact ⟨[7, 53, 73], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_342 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 342 :=
  by exact ⟨[17, 89], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_343 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 343 :=
  by exact ⟨[5, 17, 89], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_344 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 344 :=
  by exact ⟨[37, 83], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_345 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 345 :=
  by exact ⟨[19, 89], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_346 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 346 :=
  by exact ⟨[5, 19, 89], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_347 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 347 :=
  by exact ⟨[7, 19, 89], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_348 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 348 :=
  by exact ⟨[5, 7, 19, 89], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_349 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 349 :=
  by exact ⟨[11, 37, 83], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_350 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 350 :=
  by exact ⟨[11, 19, 89], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_351 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 351 :=
  by exact ⟨[13, 37, 83], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_352 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 352 :=
  by exact ⟨[23, 89], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_353 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 353 :=
  by exact ⟨[5, 23, 89], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_354 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 354 :=
  by exact ⟨[7, 23, 89], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_355 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 355 :=
  by exact ⟨[59, 71], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_356 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 356 :=
  by exact ⟨[5, 59, 71], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_357 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 357 :=
  by exact ⟨[41, 83], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_358 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 358 :=
  by exact ⟨[5, 41, 83], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_359 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 359 :=
  by exact ⟨[7, 41, 83], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_360 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 360 :=
  by exact ⟨[11, 59, 71], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_361 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 361 :=
  by exact ⟨[23, 53, 73], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_362 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 362 :=
  by exact ⟨[11, 41, 83], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_363 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 363 :=
  by exact ⟨[5, 11, 41, 83], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_364 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 364 :=
  by exact ⟨[43, 83], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_365 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 365 :=
  by exact ⟨[29, 89], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_366 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 366 :=
  by exact ⟨[5, 29, 89], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_367 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 367 :=
  by exact ⟨[59, 73], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_368 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 368 :=
  by exact ⟨[5, 59, 73], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_369 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 369 :=
  by exact ⟨[7, 59, 73], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_370 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 370 :=
  by exact ⟨[31, 89], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_371 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 371 :=
  by exact ⟨[5, 31, 89], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_372 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 372 :=
  by exact ⟨[7, 31, 89], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_373 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 373 :=
  by exact ⟨[5, 7, 31, 89], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_374 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 374 :=
  by exact ⟨[67, 67], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_375 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 375 :=
  by exact ⟨[5, 67, 67], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_376 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 376 :=
  by exact ⟨[7, 67, 67], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_377 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 377 :=
  by exact ⟨[53, 79], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_378 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 378 :=
  by exact ⟨[5, 53, 79], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_379 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 379 :=
  by exact ⟨[47, 83], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_380 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 380 :=
  by exact ⟨[5, 47, 83], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_381 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 381 :=
  by exact ⟨[7, 47, 83], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_382 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 382 :=
  by exact ⟨[11, 53, 79], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_383 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 383 :=
  by exact ⟨[5, 11, 53, 79], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_384 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 384 :=
  by exact ⟨[11, 47, 83], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_385 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 385 :=
  by exact ⟨[19, 31, 89], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_386 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 386 :=
  by exact ⟨[13, 47, 83], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_387 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 387 :=
  by exact ⟨[37, 89], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_388 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 388 :=
  by exact ⟨[5, 37, 89], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_389 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 389 :=
  by exact ⟨[7, 37, 89], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_390 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 390 :=
  by exact ⟨[29, 59, 71], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_391 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 391 :=
  by exact ⟨[17, 47, 83], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_392 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 392 :=
  by exact ⟨[97], by norm_num, by simp; norm_num, by norm_num⟩
private theorem exists_393 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 393 :=
  by exact ⟨[5, 97], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_394 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 394 :=
  by exact ⟨[7, 97], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_395 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 395 :=
  by exact ⟨[5, 7, 97], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_396 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 396 :=
  by exact ⟨[7, 7, 97], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_397 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 397 :=
  by exact ⟨[11, 97], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_398 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 398 :=
  by exact ⟨[5, 11, 97], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_399 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 399 :=
  by exact ⟨[13, 97], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_400 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 400 :=
  by exact ⟨[41, 89], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_401 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 401 :=
  by exact ⟨[5, 41, 89], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_402 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 402 :=
  by exact ⟨[7, 41, 89], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_403 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 403 :=
  by exact ⟨[5, 7, 41, 89], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_404 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 404 :=
  by exact ⟨[17, 97], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_405 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 405 :=
  by exact ⟨[59, 79], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_406 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 406 :=
  by exact ⟨[5, 59, 79], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_407 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 407 :=
  by exact ⟨[19, 97], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_408 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 408 :=
  by exact ⟨[5, 19, 97], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_409 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 409 :=
  by exact ⟨[67, 73], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_410 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 410 :=
  by exact ⟨[5, 67, 73], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_411 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 411 :=
  by exact ⟨[7, 67, 73], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_412 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 412 :=
  by exact ⟨[11, 19, 97], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_413 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 413 :=
  by exact ⟨[5, 11, 19, 97], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_414 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 414 :=
  by exact ⟨[23, 97], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_415 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 415 :=
  by exact ⟨[61, 79], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_416 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 416 :=
  by exact ⟨[5, 61, 79], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_417 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 417 :=
  by exact ⟨[7, 61, 79], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_418 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 418 :=
  by exact ⟨[5, 7, 61, 79], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_419 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 419 :=
  by exact ⟨[11, 23, 97], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_420 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 420 :=
  by exact ⟨[71, 71], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_421 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 421 :=
  by exact ⟨[5, 71, 71], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_422 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 422 :=
  by exact ⟨[47, 89], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_423 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 423 :=
  by exact ⟨[5, 47, 89], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_424 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 424 :=
  by exact ⟨[7, 47, 89], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_425 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 425 :=
  by exact ⟨[101], by norm_num, by simp; norm_num, by norm_num⟩
private theorem exists_426 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 426 :=
  by exact ⟨[5, 101], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_427 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 427 :=
  by exact ⟨[7, 101], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_428 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 428 :=
  by exact ⟨[5, 7, 101], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_429 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 429 :=
  by exact ⟨[7, 7, 101], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_430 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 430 :=
  by exact ⟨[11, 101], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_431 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 431 :=
  by exact ⟨[5, 11, 101], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_432 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 432 :=
  by exact ⟨[13, 101], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_433 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 433 :=
  by exact ⟨[5, 13, 101], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_434 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 434 :=
  by exact ⟨[7, 13, 101], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_435 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 435 :=
  by exact ⟨[11, 11, 101], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_436 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 436 :=
  by exact ⟨[23, 23, 97], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_437 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 437 :=
  by exact ⟨[17, 101], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_438 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 438 :=
  by exact ⟨[5, 17, 101], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_439 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 439 :=
  by exact ⟨[7, 17, 101], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_440 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 440 :=
  by exact ⟨[19, 101], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_441 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 441 :=
  by exact ⟨[5, 19, 101], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_442 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 442 :=
  by exact ⟨[103], by norm_num, by simp; norm_num, by norm_num⟩
private theorem exists_443 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 443 :=
  by exact ⟨[5, 103], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_444 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 444 :=
  by exact ⟨[7, 103], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_445 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 445 :=
  by exact ⟨[5, 7, 103], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_446 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 446 :=
  by exact ⟨[7, 7, 103], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_447 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 447 :=
  by exact ⟨[11, 103], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_448 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 448 :=
  by exact ⟨[5, 11, 103], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_449 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 449 :=
  by exact ⟨[13, 103], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_450 : ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = 450 :=
  by exact ⟨[5, 13, 103], by norm_num, by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl <;> norm_num, by norm_num⟩
private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = n := by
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
private theorem exists_block_321_340 (n : ℕ) (hlo : 321 ≤ n) (hhi : n ≤ 340) :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = n := by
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
private theorem exists_block_341_360 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 360) :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = n := by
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
private theorem exists_block_361_380 (n : ℕ) (hlo : 361 ≤ n) (hhi : n ≤ 380) :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = n := by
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
private theorem exists_block_381_400 (n : ℕ) (hlo : 381 ≤ n) (hhi : n ≤ 400) :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = n := by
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
private theorem exists_block_401_420 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 420) :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = n := by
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
private theorem exists_block_421_440 (n : ℕ) (hlo : 421 ≤ n) (hhi : n ≤ 440) :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = n := by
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
private theorem exists_block_441_450 (n : ℕ) (hlo : 441 ≤ n) (hhi : n ≤ 450) :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = n := by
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

private theorem exists_of_range (n : ℕ) (hn : 300 < n) (hN : n ≤ 450) :
    ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = n := by
  rcases Nat.lt_or_ge n 321 with h321 | h321
  · exact exists_block_301_320 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h321)
  rcases Nat.lt_or_ge n 341 with h341 | h341
  · exact exists_block_321_340 n h321 (Nat.lt_succ_iff.mp h341)
  rcases Nat.lt_or_ge n 361 with h361 | h361
  · exact exists_block_341_360 n h341 (Nat.lt_succ_iff.mp h361)
  rcases Nat.lt_or_ge n 381 with h381 | h381
  · exact exists_block_361_380 n h361 (Nat.lt_succ_iff.mp h381)
  rcases Nat.lt_or_ge n 401 with h401 | h401
  · exact exists_block_381_400 n h381 (Nat.lt_succ_iff.mp h401)
  rcases Nat.lt_or_ge n 421 with h421 | h421
  · exact exists_block_401_420 n h401 (Nat.lt_succ_iff.mp h421)
  rcases Nat.lt_or_ge n 441 with h441 | h441
  · exact exists_block_421_440 n h421 (Nat.lt_succ_iff.mp h441)
  exact exists_block_441_450 n h441 hN

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 450 → ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = n

def H2 : Prop :=
  ∀ n : ℕ, 450 < n → ∃ l : List ℕ, l.length ≤ 4 ∧ (∀ p ∈ l, p.Prime ∧ 5 ≤ p) ∧ (l.map (fun p => (p ^ 2 - 1) / 24)).sum = n

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a055078_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 450 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a055078_R1_H2_R1
