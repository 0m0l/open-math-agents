import OMAReductions.R_oeis_a284343_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a284343.R1.H2.R1 at n = 450 (cases in [301, 450]). -/

namespace OMA.R_oeis_a284343_R1_H2_R1_H2_R1

private theorem rep1_301 (hd : ¬ 4 ∣ 301) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 301 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 10, 14, 1, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_301 (hd : ¬ 4 ∣ 301) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 301 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 2, 2, 17, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_301 (hd : ¬ 4 ∣ 301) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 301 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 10, 10, 10, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_301 (hd : ¬ 4 ∣ 301) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 301 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 301 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 301 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_301 hd, rep2_301 hd, rep3_301 hd⟩
private theorem rep1_302 (hd : ¬ 4 ∣ 302) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 302 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 11, 12, 6, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_302 (hd : ¬ 4 ∣ 302) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 302 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 0, 2, 17, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_302 (hd : ¬ 4 ∣ 302) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 302 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 2, 8, 15, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_302 (hd : ¬ 4 ∣ 302) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 302 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 302 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 302 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_302 hd, rep2_302 hd, rep3_302 hd⟩
private theorem rep1_303 (hd : ¬ 4 ∣ 303) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 303 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 2, 3, 17, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_303 (hd : ¬ 4 ∣ 303) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 303 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 9, 11, 10, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_303 (hd : ¬ 4 ∣ 303) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 303 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 9, 11, 10, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_303 (hd : ¬ 4 ∣ 303) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 303 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 303 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 303 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_303 hd, rep2_303 hd, rep3_303 hd⟩
private theorem rep1_304 (hd : ¬ 4 ∣ 304) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 304 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_304 (hd : ¬ 4 ∣ 304) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 304 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_304 (hd : ¬ 4 ∣ 304) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 304 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_304 (hd : ¬ 4 ∣ 304) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 304 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 304 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 304 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_304 hd, rep2_304 hd, rep3_304 hd⟩
private theorem rep1_305 (hd : ¬ 4 ∣ 305) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 305 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 3, 6, 16, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_305 (hd : ¬ 4 ∣ 305) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 305 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 6, 8, 14, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_305 (hd : ¬ 4 ∣ 305) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 305 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 12, 12, 4, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_305 (hd : ¬ 4 ∣ 305) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 305 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 305 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 305 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_305 hd, rep2_305 hd, rep3_305 hd⟩
private theorem rep1_306 (hd : ¬ 4 ∣ 306) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 306 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 5, 5, 16, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_306 (hd : ¬ 4 ∣ 306) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 306 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 5, 5, 16, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_306 (hd : ¬ 4 ∣ 306) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 306 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 5, 5, 16, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_306 (hd : ¬ 4 ∣ 306) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 306 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 306 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 306 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_306 hd, rep2_306 hd, rep3_306 hd⟩
private theorem rep1_307 (hd : ¬ 4 ∣ 307) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 307 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 3, 3, 17, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_307 (hd : ¬ 4 ∣ 307) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 307 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 3, 3, 17, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_307 (hd : ¬ 4 ∣ 307) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 307 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 3, 3, 17, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_307 (hd : ¬ 4 ∣ 307) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 307 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 307 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 307 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_307 hd, rep2_307 hd, rep3_307 hd⟩
private theorem rep1_308 (hd : ¬ 4 ∣ 308) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 308 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_308 (hd : ¬ 4 ∣ 308) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 308 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_308 (hd : ¬ 4 ∣ 308) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 308 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_308 (hd : ¬ 4 ∣ 308) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 308 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 308 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 308 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_308 hd, rep2_308 hd, rep3_308 hd⟩
private theorem rep1_309 (hd : ¬ 4 ∣ 309) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 309 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 4, 6, 16, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_309 (hd : ¬ 4 ∣ 309) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 309 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 4, 6, 16, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_309 (hd : ¬ 4 ∣ 309) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 309 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 4, 6, 16, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_309 (hd : ¬ 4 ∣ 309) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 309 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 309 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 309 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_309 hd, rep2_309 hd, rep3_309 hd⟩
private theorem rep1_310 (hd : ¬ 4 ∣ 310) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 310 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 2, 4, 17, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_310 (hd : ¬ 4 ∣ 310) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 310 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 2, 4, 17, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_310 (hd : ¬ 4 ∣ 310) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 310 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 2, 4, 17, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_310 (hd : ¬ 4 ∣ 310) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 310 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 310 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 310 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_310 hd, rep2_310 hd, rep3_310 hd⟩
private theorem rep1_311 (hd : ¬ 4 ∣ 311) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 311 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 6, 7, 15, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_311 (hd : ¬ 4 ∣ 311) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 311 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 3, 3, 17, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_311 (hd : ¬ 4 ∣ 311) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 311 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 5, 9, 14, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_311 (hd : ¬ 4 ∣ 311) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 311 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 311 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 311 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_311 hd, rep2_311 hd, rep3_311 hd⟩
private theorem rep1_312 (hd : ¬ 4 ∣ 312) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 312 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_312 (hd : ¬ 4 ∣ 312) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 312 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_312 (hd : ¬ 4 ∣ 312) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 312 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_312 (hd : ¬ 4 ∣ 312) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 312 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 312 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 312 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_312 hd, rep2_312 hd, rep3_312 hd⟩
private theorem rep1_313 (hd : ¬ 4 ∣ 313) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 313 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 12, 12, 5, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_313 (hd : ¬ 4 ∣ 313) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 313 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 12, 12, 5, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_313 (hd : ¬ 4 ∣ 313) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 313 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 12, 12, 5, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_313 (hd : ¬ 4 ∣ 313) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 313 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 313 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 313 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_313 hd, rep2_313 hd, rep3_313 hd⟩
private theorem rep1_314 (hd : ¬ 4 ∣ 314) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 314 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 12, 13, 0, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_314 (hd : ¬ 4 ∣ 314) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 314 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨6, 1, 9, 14, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_314 (hd : ¬ 4 ∣ 314) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 314 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 12, 12, 5, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_314 (hd : ¬ 4 ∣ 314) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 314 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 314 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 314 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_314 hd, rep2_314 hd, rep3_314 hd⟩
private theorem rep1_315 (hd : ¬ 4 ∣ 315) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 315 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 3, 4, 17, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_315 (hd : ¬ 4 ∣ 315) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 315 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 1, 7, 16, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_315 (hd : ¬ 4 ∣ 315) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 315 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 1, 7, 16, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_315 (hd : ¬ 4 ∣ 315) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 315 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 315 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 315 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_315 hd, rep2_315 hd, rep3_315 hd⟩
private theorem rep1_316 (hd : ¬ 4 ∣ 316) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 316 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_316 (hd : ¬ 4 ∣ 316) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 316 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_316 (hd : ¬ 4 ∣ 316) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 316 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_316 (hd : ¬ 4 ∣ 316) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 316 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 316 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 316 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_316 hd, rep2_316 hd, rep3_316 hd⟩
private theorem rep1_317 (hd : ¬ 4 ∣ 317) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 317 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 6, 9, 14, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_317 (hd : ¬ 4 ∣ 317) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 317 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 12, 12, 5, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_317 (hd : ¬ 4 ∣ 317) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 317 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 8, 12, 10, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_317 (hd : ¬ 4 ∣ 317) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 317 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 317 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 317 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_317 hd, rep2_317 hd, rep3_317 hd⟩
private theorem rep1_318 (hd : ¬ 4 ∣ 318) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 318 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 5, 6, 16, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_318 (hd : ¬ 4 ∣ 318) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 318 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 3, 7, 16, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_318 (hd : ¬ 4 ∣ 318) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 318 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 3, 7, 16, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_318 (hd : ¬ 4 ∣ 318) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 318 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 318 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 318 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_318 hd, rep2_318 hd, rep3_318 hd⟩
private theorem rep1_319 (hd : ¬ 4 ∣ 319) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 319 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 1, 5, 17, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_319 (hd : ¬ 4 ∣ 319) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 319 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 1, 5, 17, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_319 (hd : ¬ 4 ∣ 319) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 319 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 1, 5, 17, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_319 (hd : ¬ 4 ∣ 319) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 319 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 319 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 319 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_319 hd, rep2_319 hd, rep3_319 hd⟩
private theorem rep1_320 (hd : ¬ 4 ∣ 320) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 320 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_320 (hd : ¬ 4 ∣ 320) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 320 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_320 (hd : ¬ 4 ∣ 320) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 320 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_320 (hd : ¬ 4 ∣ 320) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 320 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 320 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 320 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_320 hd, rep2_320 hd, rep3_320 hd⟩
private theorem rep1_321 (hd : ¬ 4 ∣ 321) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 321 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 4, 4, 17, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_321 (hd : ¬ 4 ∣ 321) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 321 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 4, 4, 17, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_321 (hd : ¬ 4 ∣ 321) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 321 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 4, 4, 17, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_321 (hd : ¬ 4 ∣ 321) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 321 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 321 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 321 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_321 hd, rep2_321 hd, rep3_321 hd⟩
private theorem rep1_322 (hd : ¬ 4 ∣ 322) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 322 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 10, 11, 10, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_322 (hd : ¬ 4 ∣ 322) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 322 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨16, 1, 1, 8, by norm_num, by norm_num, ?_⟩; right; exact ⟨2, by norm_num⟩
private theorem rep3_322 (hd : ¬ 4 ∣ 322) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 322 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 4, 4, 17, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_322 (hd : ¬ 4 ∣ 322) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 322 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 322 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 322 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_322 hd, rep2_322 hd, rep3_322 hd⟩
private theorem rep1_323 (hd : ¬ 4 ∣ 323) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 323 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 7, 7, 15, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_323 (hd : ¬ 4 ∣ 323) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 323 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 7, 7, 15, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_323 (hd : ¬ 4 ∣ 323) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 323 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 7, 7, 15, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_323 (hd : ¬ 4 ∣ 323) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 323 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 323 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 323 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_323 hd, rep2_323 hd, rep3_323 hd⟩
private theorem rep1_324 (hd : ¬ 4 ∣ 324) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 324 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_324 (hd : ¬ 4 ∣ 324) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 324 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_324 (hd : ¬ 4 ∣ 324) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 324 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_324 (hd : ¬ 4 ∣ 324) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 324 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 324 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 324 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_324 hd, rep2_324 hd, rep3_324 hd⟩
private theorem rep1_325 (hd : ¬ 4 ∣ 325) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 325 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 4, 7, 16, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_325 (hd : ¬ 4 ∣ 325) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 325 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 4, 4, 17, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_325 (hd : ¬ 4 ∣ 325) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 325 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 0, 0, 18, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_325 (hd : ¬ 4 ∣ 325) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 325 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 325 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 325 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_325 hd, rep2_325 hd, rep3_325 hd⟩
private theorem rep1_326 (hd : ¬ 4 ∣ 326) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 326 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 1, 1, 18, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_326 (hd : ¬ 4 ∣ 326) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 326 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 1, 1, 18, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_326 (hd : ¬ 4 ∣ 326) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 326 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 1, 1, 18, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_326 (hd : ¬ 4 ∣ 326) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 326 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 326 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 326 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_326 hd, rep2_326 hd, rep3_326 hd⟩
private theorem rep1_327 (hd : ¬ 4 ∣ 327) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 327 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 7, 9, 14, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_327 (hd : ¬ 4 ∣ 327) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 327 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 7, 9, 14, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_327 (hd : ¬ 4 ∣ 327) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 327 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 1, 1, 18, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_327 (hd : ¬ 4 ∣ 327) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 327 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 327 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 327 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_327 hd, rep2_327 hd, rep3_327 hd⟩
private theorem rep1_328 (hd : ¬ 4 ∣ 328) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 328 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_328 (hd : ¬ 4 ∣ 328) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 328 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_328 (hd : ¬ 4 ∣ 328) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 328 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_328 (hd : ¬ 4 ∣ 328) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 328 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 328 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 328 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_328 hd, rep2_328 hd, rep3_328 hd⟩
private theorem rep1_329 (hd : ¬ 4 ∣ 329) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 329 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 0, 2, 18, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_329 (hd : ¬ 4 ∣ 329) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 329 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 0, 2, 18, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_329 (hd : ¬ 4 ∣ 329) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 329 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 0, 2, 18, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_329 (hd : ¬ 4 ∣ 329) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 329 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 329 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 329 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_329 hd, rep2_329 hd, rep3_329 hd⟩
private theorem rep1_330 (hd : ¬ 4 ∣ 330) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 330 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 1, 2, 18, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_330 (hd : ¬ 4 ∣ 330) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 330 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 1, 1, 18, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_330 (hd : ¬ 4 ∣ 330) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 330 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 7, 9, 14, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_330 (hd : ¬ 4 ∣ 330) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 330 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 330 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 330 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_330 hd, rep2_330 hd, rep3_330 hd⟩
private theorem rep1_331 (hd : ¬ 4 ∣ 331) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 331 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 9, 9, 13, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_331 (hd : ¬ 4 ∣ 331) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 331 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 9, 9, 13, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_331 (hd : ¬ 4 ∣ 331) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 331 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 9, 9, 13, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_331 (hd : ¬ 4 ∣ 331) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 331 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 331 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 331 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_331 hd, rep2_331 hd, rep3_331 hd⟩
private theorem rep1_332 (hd : ¬ 4 ∣ 332) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 332 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_332 (hd : ¬ 4 ∣ 332) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 332 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_332 (hd : ¬ 4 ∣ 332) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 332 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_332 (hd : ¬ 4 ∣ 332) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 332 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 332 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 332 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_332 hd, rep2_332 hd, rep3_332 hd⟩
private theorem rep1_333 (hd : ¬ 4 ∣ 333) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 333 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 2, 6, 17, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_333 (hd : ¬ 4 ∣ 333) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 333 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 2, 6, 17, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_333 (hd : ¬ 4 ∣ 333) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 333 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 2, 2, 18, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_333 (hd : ¬ 4 ∣ 333) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 333 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 333 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 333 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_333 hd, rep2_333 hd, rep3_333 hd⟩
private theorem rep1_334 (hd : ¬ 4 ∣ 334) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 334 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 8, 10, 13, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_334 (hd : ¬ 4 ∣ 334) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 334 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 8, 10, 13, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_334 (hd : ¬ 4 ∣ 334) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 334 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 8, 10, 13, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_334 (hd : ¬ 4 ∣ 334) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 334 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 334 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 334 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_334 hd, rep2_334 hd, rep3_334 hd⟩
private theorem rep1_335 (hd : ¬ 4 ∣ 335) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 335 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 1, 3, 18, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_335 (hd : ¬ 4 ∣ 335) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 335 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 1, 3, 18, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_335 (hd : ¬ 4 ∣ 335) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 335 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 1, 3, 18, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_335 (hd : ¬ 4 ∣ 335) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 335 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 335 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 335 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_335 hd, rep2_335 hd, rep3_335 hd⟩
private theorem rep1_336 (hd : ¬ 4 ∣ 336) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 336 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_336 (hd : ¬ 4 ∣ 336) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 336 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_336 (hd : ¬ 4 ∣ 336) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 336 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_336 (hd : ¬ 4 ∣ 336) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 336 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 336 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 336 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_336 hd, rep2_336 hd, rep3_336 hd⟩
private theorem rep1_337 (hd : ¬ 4 ∣ 337) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 337 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 12, 12, 7, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_337 (hd : ¬ 4 ∣ 337) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 337 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 12, 12, 7, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_337 (hd : ¬ 4 ∣ 337) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 337 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 12, 12, 7, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_337 (hd : ¬ 4 ∣ 337) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 337 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 337 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 337 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_337 hd, rep2_337 hd, rep3_337 hd⟩
private theorem rep1_338 (hd : ¬ 4 ∣ 338) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 338 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 13, 13, 0, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_338 (hd : ¬ 4 ∣ 338) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 338 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 13, 13, 0, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_338 (hd : ¬ 4 ∣ 338) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 338 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 13, 13, 0, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_338 (hd : ¬ 4 ∣ 338) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 338 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 338 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 338 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_338 hd, rep2_338 hd, rep3_338 hd⟩
private theorem rep1_339 (hd : ¬ 4 ∣ 339) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 339 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 5, 5, 17, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_339 (hd : ¬ 4 ∣ 339) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 339 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 5, 5, 17, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_339 (hd : ¬ 4 ∣ 339) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 339 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 5, 5, 17, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_339 (hd : ¬ 4 ∣ 339) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 339 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 339 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 339 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_339 hd, rep2_339 hd, rep3_339 hd⟩
private theorem rep1_340 (hd : ¬ 4 ∣ 340) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 340 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_340 (hd : ¬ 4 ∣ 340) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 340 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_340 (hd : ¬ 4 ∣ 340) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 340 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_340 (hd : ¬ 4 ∣ 340) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 340 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 340 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 340 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_340 hd, rep2_340 hd, rep3_340 hd⟩
private theorem rep1_341 (hd : ¬ 4 ∣ 341) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 341 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 12, 14, 0, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_341 (hd : ¬ 4 ∣ 341) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 341 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 12, 14, 0, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_341 (hd : ¬ 4 ∣ 341) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 341 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 12, 14, 0, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_341 (hd : ¬ 4 ∣ 341) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 341 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 341 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 341 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_341 hd, rep2_341 hd, rep3_341 hd⟩
private theorem rep1_342 (hd : ¬ 4 ∣ 342) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 342 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 3, 3, 18, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_342 (hd : ¬ 4 ∣ 342) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 342 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 3, 3, 18, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_342 (hd : ¬ 4 ∣ 342) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 342 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 3, 3, 18, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_342 (hd : ¬ 4 ∣ 342) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 342 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 342 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 342 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_342 hd, rep2_342 hd, rep3_342 hd⟩
private theorem rep1_343 (hd : ¬ 4 ∣ 343) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 343 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 10, 11, 11, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_343 (hd : ¬ 4 ∣ 343) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 343 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 5, 5, 17, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_343 (hd : ¬ 4 ∣ 343) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 343 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 3, 3, 18, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_343 (hd : ¬ 4 ∣ 343) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 343 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 343 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 343 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_343 hd, rep2_343 hd, rep3_343 hd⟩
private theorem rep1_344 (hd : ¬ 4 ∣ 344) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 344 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_344 (hd : ¬ 4 ∣ 344) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 344 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_344 (hd : ¬ 4 ∣ 344) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 344 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_344 (hd : ¬ 4 ∣ 344) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 344 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 344 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 344 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_344 hd, rep2_344 hd, rep3_344 hd⟩
private theorem rep1_345 (hd : ¬ 4 ∣ 345) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 345 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 2, 4, 18, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_345 (hd : ¬ 4 ∣ 345) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 345 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 2, 4, 18, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_345 (hd : ¬ 4 ∣ 345) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 345 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 2, 4, 18, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_345 (hd : ¬ 4 ∣ 345) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 345 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 345 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 345 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_345 hd, rep2_345 hd, rep3_345 hd⟩
private theorem rep1_346 (hd : ¬ 4 ∣ 346) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 346 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 6, 9, 15, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_346 (hd : ¬ 4 ∣ 346) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 346 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 3, 3, 18, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_346 (hd : ¬ 4 ∣ 346) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 346 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨5, 8, 16, 1, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_346 (hd : ¬ 4 ∣ 346) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 346 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 346 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 346 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_346 hd, rep2_346 hd, rep3_346 hd⟩
private theorem rep1_347 (hd : ¬ 4 ∣ 347) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 347 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 13, 13, 3, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_347 (hd : ¬ 4 ∣ 347) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 347 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 13, 13, 3, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_347 (hd : ¬ 4 ∣ 347) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 347 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 13, 13, 3, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_347 (hd : ¬ 4 ∣ 347) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 347 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 347 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 347 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_347 hd, rep2_347 hd, rep3_347 hd⟩
private theorem rep1_348 (hd : ¬ 4 ∣ 348) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 348 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_348 (hd : ¬ 4 ∣ 348) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 348 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_348 (hd : ¬ 4 ∣ 348) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 348 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_348 (hd : ¬ 4 ∣ 348) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 348 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 348 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 348 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_348 hd, rep2_348 hd, rep3_348 hd⟩
private theorem rep1_349 (hd : ¬ 4 ∣ 349) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 349 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 5, 8, 16, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_349 (hd : ¬ 4 ∣ 349) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 349 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 10, 14, 7, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_349 (hd : ¬ 4 ∣ 349) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 349 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 10, 14, 7, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_349 (hd : ¬ 4 ∣ 349) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 349 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 349 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 349 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_349 hd, rep2_349 hd, rep3_349 hd⟩
private theorem rep1_350 (hd : ¬ 4 ∣ 350) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 350 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 3, 4, 18, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_350 (hd : ¬ 4 ∣ 350) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 350 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 12, 14, 3, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_350 (hd : ¬ 4 ∣ 350) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 350 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 12, 14, 3, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_350 (hd : ¬ 4 ∣ 350) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 350 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 350 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 350 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_350 hd, rep2_350 hd, rep3_350 hd⟩
private theorem rep1_351 (hd : ¬ 4 ∣ 351) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 351 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 5, 6, 17, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_351 (hd : ¬ 4 ∣ 351) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 351 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 3, 7, 17, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_351 (hd : ¬ 4 ∣ 351) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 351 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 3, 7, 17, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_351 (hd : ¬ 4 ∣ 351) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 351 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 351 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 351 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_351 hd, rep2_351 hd, rep3_351 hd⟩
private theorem rep1_352 (hd : ¬ 4 ∣ 352) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 352 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_352 (hd : ¬ 4 ∣ 352) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 352 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_352 (hd : ¬ 4 ∣ 352) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 352 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_352 (hd : ¬ 4 ∣ 352) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 352 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 352 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 352 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_352 hd, rep2_352 hd, rep3_352 hd⟩
private theorem rep1_353 (hd : ¬ 4 ∣ 353) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 353 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 8, 8, 15, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_353 (hd : ¬ 4 ∣ 353) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 353 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 8, 8, 15, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_353 (hd : ¬ 4 ∣ 353) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 353 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 8, 8, 15, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_353 (hd : ¬ 4 ∣ 353) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 353 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 353 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 353 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_353 hd, rep2_353 hd, rep3_353 hd⟩
private theorem rep1_354 (hd : ¬ 4 ∣ 354) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 354 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 7, 7, 16, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_354 (hd : ¬ 4 ∣ 354) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 354 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 7, 7, 16, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_354 (hd : ¬ 4 ∣ 354) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 354 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 7, 7, 16, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_354 (hd : ¬ 4 ∣ 354) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 354 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 354 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 354 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_354 hd, rep2_354 hd, rep3_354 hd⟩
private theorem rep1_355 (hd : ¬ 4 ∣ 355) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 355 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 11, 13, 8, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_355 (hd : ¬ 4 ∣ 355) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 355 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 11, 13, 8, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_355 (hd : ¬ 4 ∣ 355) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 355 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 7, 7, 16, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_355 (hd : ¬ 4 ∣ 355) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 355 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 355 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 355 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_355 hd, rep2_355 hd, rep3_355 hd⟩
private theorem rep1_356 (hd : ¬ 4 ∣ 356) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 356 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_356 (hd : ¬ 4 ∣ 356) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 356 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_356 (hd : ¬ 4 ∣ 356) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 356 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_356 (hd : ¬ 4 ∣ 356) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 356 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 356 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 356 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_356 hd, rep2_356 hd, rep3_356 hd⟩
private theorem rep1_357 (hd : ¬ 4 ∣ 357) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 357 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 6, 8, 16, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_357 (hd : ¬ 4 ∣ 357) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 357 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 6, 8, 16, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_357 (hd : ¬ 4 ∣ 357) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 357 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 4, 4, 18, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_357 (hd : ¬ 4 ∣ 357) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 357 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 357 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 357 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_357 hd, rep2_357 hd, rep3_357 hd⟩
private theorem rep1_358 (hd : ¬ 4 ∣ 358) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 358 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 9, 9, 14, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_358 (hd : ¬ 4 ∣ 358) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 358 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 9, 9, 14, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_358 (hd : ¬ 4 ∣ 358) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 358 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 9, 9, 14, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_358 (hd : ¬ 4 ∣ 358) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 358 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 358 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 358 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_358 hd, rep2_358 hd, rep3_358 hd⟩
private theorem rep1_359 (hd : ¬ 4 ∣ 359) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 359 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 3, 5, 18, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_359 (hd : ¬ 4 ∣ 359) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 359 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 3, 5, 18, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_359 (hd : ¬ 4 ∣ 359) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 359 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 3, 5, 18, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_359 (hd : ¬ 4 ∣ 359) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 359 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 359 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 359 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_359 hd, rep2_359 hd, rep3_359 hd⟩
private theorem rep1_360 (hd : ¬ 4 ∣ 360) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 360 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_360 (hd : ¬ 4 ∣ 360) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 360 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_360 (hd : ¬ 4 ∣ 360) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 360 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_360 (hd : ¬ 4 ∣ 360) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 360 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 360 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 360 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_360 hd, rep2_360 hd, rep3_360 hd⟩
private theorem rep1_361 (hd : ¬ 4 ∣ 361) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 361 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 0, 0, 19, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_361 (hd : ¬ 4 ∣ 361) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 361 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 0, 0, 19, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_361 (hd : ¬ 4 ∣ 361) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 361 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 0, 0, 19, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_361 (hd : ¬ 4 ∣ 361) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 361 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 361 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 361 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_361 hd, rep2_361 hd, rep3_361 hd⟩
private theorem rep1_362 (hd : ¬ 4 ∣ 362) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 362 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 4, 9, 16, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_362 (hd : ¬ 4 ∣ 362) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 362 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 9, 9, 14, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_362 (hd : ¬ 4 ∣ 362) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 362 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 0, 0, 19, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_362 (hd : ¬ 4 ∣ 362) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 362 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 362 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 362 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_362 hd, rep2_362 hd, rep3_362 hd⟩
private theorem rep1_363 (hd : ¬ 4 ∣ 363) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 363 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 1, 1, 19, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_363 (hd : ¬ 4 ∣ 363) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 363 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 1, 1, 19, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_363 (hd : ¬ 4 ∣ 363) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 363 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 1, 1, 19, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_363 (hd : ¬ 4 ∣ 363) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 363 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 363 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 363 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_363 hd, rep2_363 hd, rep3_363 hd⟩
private theorem rep1_364 (hd : ¬ 4 ∣ 364) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 364 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_364 (hd : ¬ 4 ∣ 364) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 364 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_364 (hd : ¬ 4 ∣ 364) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 364 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_364 (hd : ¬ 4 ∣ 364) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 364 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 364 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 364 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_364 hd, rep2_364 hd, rep3_364 hd⟩
private theorem rep1_365 (hd : ¬ 4 ∣ 365) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 365 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 6, 10, 15, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_365 (hd : ¬ 4 ∣ 365) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 365 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 0, 0, 19, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_365 (hd : ¬ 4 ∣ 365) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 365 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 6, 10, 15, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_365 (hd : ¬ 4 ∣ 365) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 365 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 365 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 365 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_365 hd, rep2_365 hd, rep3_365 hd⟩
private theorem rep1_366 (hd : ¬ 4 ∣ 366) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 366 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 0, 2, 19, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_366 (hd : ¬ 4 ∣ 366) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 366 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 0, 2, 19, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_366 (hd : ¬ 4 ∣ 366) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 366 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 0, 2, 19, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_366 (hd : ¬ 4 ∣ 366) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 366 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 366 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 366 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_366 hd, rep2_366 hd, rep3_366 hd⟩
private theorem rep1_367 (hd : ¬ 4 ∣ 367) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 367 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 1, 2, 19, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_367 (hd : ¬ 4 ∣ 367) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 367 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 1, 1, 19, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_367 (hd : ¬ 4 ∣ 367) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 367 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 5, 7, 17, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_367 (hd : ¬ 4 ∣ 367) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 367 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 367 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 367 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_367 hd, rep2_367 hd, rep3_367 hd⟩
private theorem rep1_368 (hd : ¬ 4 ∣ 368) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 368 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_368 (hd : ¬ 4 ∣ 368) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 368 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_368 (hd : ¬ 4 ∣ 368) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 368 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_368 (hd : ¬ 4 ∣ 368) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 368 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 368 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 368 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_368 hd, rep2_368 hd, rep3_368 hd⟩
private theorem rep1_369 (hd : ¬ 4 ∣ 369) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 369 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 2, 2, 19, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_369 (hd : ¬ 4 ∣ 369) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 369 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 2, 2, 19, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_369 (hd : ¬ 4 ∣ 369) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 369 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 2, 2, 19, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_369 (hd : ¬ 4 ∣ 369) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 369 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 369 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 369 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_369 hd, rep2_369 hd, rep3_369 hd⟩
private theorem rep1_370 (hd : ¬ 4 ∣ 370) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 370 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 7, 8, 16, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_370 (hd : ¬ 4 ∣ 370) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 370 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 7, 11, 14, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_370 (hd : ¬ 4 ∣ 370) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 370 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 2, 2, 19, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_370 (hd : ¬ 4 ∣ 370) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 370 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 370 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 370 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_370 hd, rep2_370 hd, rep3_370 hd⟩
private theorem rep1_371 (hd : ¬ 4 ∣ 371) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 371 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 8, 9, 15, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_371 (hd : ¬ 4 ∣ 371) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 371 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 7, 13, 12, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_371 (hd : ¬ 4 ∣ 371) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 371 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 5, 9, 16, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_371 (hd : ¬ 4 ∣ 371) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 371 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 371 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 371 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_371 hd, rep2_371 hd, rep3_371 hd⟩
private theorem rep1_372 (hd : ¬ 4 ∣ 372) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 372 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_372 (hd : ¬ 4 ∣ 372) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 372 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_372 (hd : ¬ 4 ∣ 372) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 372 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_372 (hd : ¬ 4 ∣ 372) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 372 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 372 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 372 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_372 hd, rep2_372 hd, rep3_372 hd⟩
private theorem rep1_373 (hd : ¬ 4 ∣ 373) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 373 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 3, 6, 18, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_373 (hd : ¬ 4 ∣ 373) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 373 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 2, 2, 19, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_373 (hd : ¬ 4 ∣ 373) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 373 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 4, 8, 17, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_373 (hd : ¬ 4 ∣ 373) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 373 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 373 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 373 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_373 hd, rep2_373 hd, rep3_373 hd⟩
private theorem rep1_374 (hd : ¬ 4 ∣ 374) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 374 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 5, 5, 18, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_374 (hd : ¬ 4 ∣ 374) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 374 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 5, 5, 18, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_374 (hd : ¬ 4 ∣ 374) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 374 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 5, 5, 18, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_374 (hd : ¬ 4 ∣ 374) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 374 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 374 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 374 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_374 hd, rep2_374 hd, rep3_374 hd⟩
private theorem rep1_375 (hd : ¬ 4 ∣ 375) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 375 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 2, 3, 19, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_375 (hd : ¬ 4 ∣ 375) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 375 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 9, 13, 11, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_375 (hd : ¬ 4 ∣ 375) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 375 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 5, 5, 18, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_375 (hd : ¬ 4 ∣ 375) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 375 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 375 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 375 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_375 hd, rep2_375 hd, rep3_375 hd⟩
private theorem rep1_376 (hd : ¬ 4 ∣ 376) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 376 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_376 (hd : ¬ 4 ∣ 376) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 376 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_376 (hd : ¬ 4 ∣ 376) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 376 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_376 (hd : ¬ 4 ∣ 376) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 376 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 376 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 376 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_376 hd, rep2_376 hd, rep3_376 hd⟩
private theorem rep1_377 (hd : ¬ 4 ∣ 377) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 377 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 4, 6, 18, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_377 (hd : ¬ 4 ∣ 377) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 377 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 4, 6, 18, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_377 (hd : ¬ 4 ∣ 377) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 377 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 4, 6, 18, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_377 (hd : ¬ 4 ∣ 377) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 377 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 377 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 377 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_377 hd, rep2_377 hd, rep3_377 hd⟩
private theorem rep1_378 (hd : ¬ 4 ∣ 378) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 378 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 9, 10, 14, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_378 (hd : ¬ 4 ∣ 378) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 378 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 5, 5, 18, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_378 (hd : ¬ 4 ∣ 378) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 378 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 4, 8, 17, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_378 (hd : ¬ 4 ∣ 378) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 378 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 378 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 378 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_378 hd, rep2_378 hd, rep3_378 hd⟩
private theorem rep1_379 (hd : ¬ 4 ∣ 379) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 379 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 3, 3, 19, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_379 (hd : ¬ 4 ∣ 379) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 379 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 3, 3, 19, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_379 (hd : ¬ 4 ∣ 379) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 379 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 3, 3, 19, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_379 (hd : ¬ 4 ∣ 379) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 379 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 379 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 379 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_379 hd, rep2_379 hd, rep3_379 hd⟩
private theorem rep1_380 (hd : ¬ 4 ∣ 380) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 380 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_380 (hd : ¬ 4 ∣ 380) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 380 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_380 (hd : ¬ 4 ∣ 380) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 380 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_380 (hd : ¬ 4 ∣ 380) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 380 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 380 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 380 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_380 hd, rep2_380 hd, rep3_380 hd⟩
private theorem rep1_381 (hd : ¬ 4 ∣ 381) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 381 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 0, 4, 19, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_381 (hd : ¬ 4 ∣ 381) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 381 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 0, 4, 19, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_381 (hd : ¬ 4 ∣ 381) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 381 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 0, 4, 19, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_381 (hd : ¬ 4 ∣ 381) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 381 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 381 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 381 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_381 hd, rep2_381 hd, rep3_381 hd⟩
private theorem rep1_382 (hd : ¬ 4 ∣ 382) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 382 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 2, 4, 19, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_382 (hd : ¬ 4 ∣ 382) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 382 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 2, 4, 19, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_382 (hd : ¬ 4 ∣ 382) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 382 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 2, 4, 19, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_382 (hd : ¬ 4 ∣ 382) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 382 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 382 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 382 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_382 hd, rep2_382 hd, rep3_382 hd⟩
private theorem rep1_383 (hd : ¬ 4 ∣ 383) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 383 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 1, 7, 18, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_383 (hd : ¬ 4 ∣ 383) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 383 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 3, 3, 19, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_383 (hd : ¬ 4 ∣ 383) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 383 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 1, 7, 18, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_383 (hd : ¬ 4 ∣ 383) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 383 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 383 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 383 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_383 hd, rep2_383 hd, rep3_383 hd⟩
private theorem rep1_384 (hd : ¬ 4 ∣ 384) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 384 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_384 (hd : ¬ 4 ∣ 384) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 384 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_384 (hd : ¬ 4 ∣ 384) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 384 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_384 (hd : ¬ 4 ∣ 384) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 384 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 384 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 384 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_384 hd, rep2_384 hd, rep3_384 hd⟩
private theorem rep1_385 (hd : ¬ 4 ∣ 385) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 385 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 8, 11, 14, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_385 (hd : ¬ 4 ∣ 385) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 385 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 4, 6, 18, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_385 (hd : ¬ 4 ∣ 385) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 385 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 8, 8, 16, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_385 (hd : ¬ 4 ∣ 385) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 385 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 385 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 385 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_385 hd, rep2_385 hd, rep3_385 hd⟩
private theorem rep1_386 (hd : ¬ 4 ∣ 386) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 386 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 11, 11, 12, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_386 (hd : ¬ 4 ∣ 386) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 386 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 11, 11, 12, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_386 (hd : ¬ 4 ∣ 386) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 386 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 11, 11, 12, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_386 (hd : ¬ 4 ∣ 386) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 386 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 386 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 386 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_386 hd, rep2_386 hd, rep3_386 hd⟩
private theorem rep1_387 (hd : ¬ 4 ∣ 387) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 387 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 7, 7, 17, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_387 (hd : ¬ 4 ∣ 387) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 387 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 7, 7, 17, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_387 (hd : ¬ 4 ∣ 387) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 387 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 7, 7, 17, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_387 (hd : ¬ 4 ∣ 387) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 387 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 387 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 387 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_387 hd, rep2_387 hd, rep3_387 hd⟩
private theorem rep1_388 (hd : ¬ 4 ∣ 388) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 388 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_388 (hd : ¬ 4 ∣ 388) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 388 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_388 (hd : ¬ 4 ∣ 388) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 388 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_388 (hd : ¬ 4 ∣ 388) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 388 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 388 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 388 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_388 hd, rep2_388 hd, rep3_388 hd⟩
private theorem rep1_389 (hd : ¬ 4 ∣ 389) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 389 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 10, 12, 12, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_389 (hd : ¬ 4 ∣ 389) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 389 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 10, 12, 12, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_389 (hd : ¬ 4 ∣ 389) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 389 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 10, 12, 12, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_389 (hd : ¬ 4 ∣ 389) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 389 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 389 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 389 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_389 hd, rep2_389 hd, rep3_389 hd⟩
private theorem rep1_390 (hd : ¬ 4 ∣ 390) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 390 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 6, 8, 17, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_390 (hd : ¬ 4 ∣ 390) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 390 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 6, 8, 17, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_390 (hd : ¬ 4 ∣ 390) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 390 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 6, 8, 17, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_390 (hd : ¬ 4 ∣ 390) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 390 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 390 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 390 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_390 hd, rep2_390 hd, rep3_390 hd⟩
private theorem rep1_391 (hd : ¬ 4 ∣ 391) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 391 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 10, 11, 13, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_391 (hd : ¬ 4 ∣ 391) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 391 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 11, 13, 10, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_391 (hd : ¬ 4 ∣ 391) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 391 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 11, 13, 10, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_391 (hd : ¬ 4 ∣ 391) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 391 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 391 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 391 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_391 hd, rep2_391 hd, rep3_391 hd⟩
private theorem rep1_392 (hd : ¬ 4 ∣ 392) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 392 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_392 (hd : ¬ 4 ∣ 392) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 392 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_392 (hd : ¬ 4 ∣ 392) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 392 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_392 (hd : ¬ 4 ∣ 392) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 392 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 392 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 392 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_392 hd, rep2_392 hd, rep3_392 hd⟩
private theorem rep1_393 (hd : ¬ 4 ∣ 393) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 393 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 4, 4, 19, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_393 (hd : ¬ 4 ∣ 393) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 393 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 4, 4, 19, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_393 (hd : ¬ 4 ∣ 393) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 393 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 4, 4, 19, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_393 (hd : ¬ 4 ∣ 393) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 393 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 393 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 393 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_393 hd, rep2_393 hd, rep3_393 hd⟩
private theorem rep1_394 (hd : ¬ 4 ∣ 394) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 394 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 2, 5, 19, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_394 (hd : ¬ 4 ∣ 394) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 394 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨8, 5, 17, 4, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_394 (hd : ¬ 4 ∣ 394) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 394 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 4, 4, 19, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_394 (hd : ¬ 4 ∣ 394) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 394 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 394 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 394 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_394 hd, rep2_394 hd, rep3_394 hd⟩
private theorem rep1_395 (hd : ¬ 4 ∣ 395) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 395 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 12, 13, 9, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_395 (hd : ¬ 4 ∣ 395) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 395 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 13, 15, 0, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_395 (hd : ¬ 4 ∣ 395) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 395 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 13, 15, 0, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_395 (hd : ¬ 4 ∣ 395) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 395 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 395 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 395 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_395 hd, rep2_395 hd, rep3_395 hd⟩
private theorem rep1_396 (hd : ¬ 4 ∣ 396) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 396 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_396 (hd : ¬ 4 ∣ 396) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 396 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_396 (hd : ¬ 4 ∣ 396) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 396 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_396 (hd : ¬ 4 ∣ 396) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 396 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 396 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 396 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_396 hd, rep2_396 hd, rep3_396 hd⟩
private theorem rep1_397 (hd : ¬ 4 ∣ 397) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 397 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨6, 6, 10, 15, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep2_397 (hd : ¬ 4 ∣ 397) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 397 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 4, 4, 19, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_397 (hd : ¬ 4 ∣ 397) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 397 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 6, 6, 18, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_397 (hd : ¬ 4 ∣ 397) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 397 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 397 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 397 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_397 hd, rep2_397 hd, rep3_397 hd⟩
private theorem rep1_398 (hd : ¬ 4 ∣ 398) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 398 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 9, 12, 13, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_398 (hd : ¬ 4 ∣ 398) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 398 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 9, 13, 12, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_398 (hd : ¬ 4 ∣ 398) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 398 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 9, 13, 12, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_398 (hd : ¬ 4 ∣ 398) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 398 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 398 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 398 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_398 hd, rep2_398 hd, rep3_398 hd⟩
private theorem rep1_399 (hd : ¬ 4 ∣ 399) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 399 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 5, 7, 18, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_399 (hd : ¬ 4 ∣ 399) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 399 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 5, 7, 18, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_399 (hd : ¬ 4 ∣ 399) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 399 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 5, 7, 18, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_399 (hd : ¬ 4 ∣ 399) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 399 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 399 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 399 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_399 hd, rep2_399 hd, rep3_399 hd⟩
private theorem rep1_400 (hd : ¬ 4 ∣ 400) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 400 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_400 (hd : ¬ 4 ∣ 400) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 400 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_400 (hd : ¬ 4 ∣ 400) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 400 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_400 (hd : ¬ 4 ∣ 400) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 400 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 400 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 400 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_400 hd, rep2_400 hd, rep3_400 hd⟩
private theorem rep1_401 (hd : ¬ 4 ∣ 401) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 401 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 14, 14, 3, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_401 (hd : ¬ 4 ∣ 401) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 401 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 14, 14, 3, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_401 (hd : ¬ 4 ∣ 401) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 401 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 14, 14, 3, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_401 (hd : ¬ 4 ∣ 401) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 401 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 401 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 401 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_401 hd, rep2_401 hd, rep3_401 hd⟩
private theorem rep1_402 (hd : ¬ 4 ∣ 402) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 402 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 1, 1, 20, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_402 (hd : ¬ 4 ∣ 402) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 402 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 1, 1, 20, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_402 (hd : ¬ 4 ∣ 402) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 402 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 1, 1, 20, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_402 (hd : ¬ 4 ∣ 402) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 402 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 402 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 402 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_402 hd, rep2_402 hd, rep3_402 hd⟩
private theorem rep1_403 (hd : ¬ 4 ∣ 403) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 403 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 4, 5, 19, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_403 (hd : ¬ 4 ∣ 403) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 403 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 13, 15, 0, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_403 (hd : ¬ 4 ∣ 403) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 403 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 1, 1, 20, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_403 (hd : ¬ 4 ∣ 403) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 403 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 403 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 403 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_403 hd, rep2_403 hd, rep3_403 hd⟩
private theorem rep1_404 (hd : ¬ 4 ∣ 404) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 404 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_404 (hd : ¬ 4 ∣ 404) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 404 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_404 (hd : ¬ 4 ∣ 404) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 404 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_404 (hd : ¬ 4 ∣ 404) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 404 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 404 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 404 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_404 hd, rep2_404 hd, rep3_404 hd⟩
private theorem rep1_405 (hd : ¬ 4 ∣ 405) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 405 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 0, 2, 20, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_405 (hd : ¬ 4 ∣ 405) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 405 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 0, 2, 20, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_405 (hd : ¬ 4 ∣ 405) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 405 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 0, 2, 20, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_405 (hd : ¬ 4 ∣ 405) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 405 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 405 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 405 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_405 hd, rep2_405 hd, rep3_405 hd⟩
private theorem rep1_406 (hd : ¬ 4 ∣ 406) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 406 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 1, 2, 20, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_406 (hd : ¬ 4 ∣ 406) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 406 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 1, 1, 20, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_406 (hd : ¬ 4 ∣ 406) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 406 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 0, 6, 19, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_406 (hd : ¬ 4 ∣ 406) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 406 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 406 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 406 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_406 hd, rep2_406 hd, rep3_406 hd⟩
private theorem rep1_407 (hd : ¬ 4 ∣ 407) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 407 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 9, 10, 15, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_407 (hd : ¬ 4 ∣ 407) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 407 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 5, 7, 18, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_407 (hd : ¬ 4 ∣ 407) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 407 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 13, 15, 3, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_407 (hd : ¬ 4 ∣ 407) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 407 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 407 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 407 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_407 hd, rep2_407 hd, rep3_407 hd⟩
private theorem rep1_408 (hd : ¬ 4 ∣ 408) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 408 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_408 (hd : ¬ 4 ∣ 408) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 408 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_408 (hd : ¬ 4 ∣ 408) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 408 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_408 (hd : ¬ 4 ∣ 408) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 408 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 408 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 408 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_408 hd, rep2_408 hd, rep3_408 hd⟩
private theorem rep1_409 (hd : ¬ 4 ∣ 409) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 409 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 12, 12, 11, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_409 (hd : ¬ 4 ∣ 409) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 409 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 12, 12, 11, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_409 (hd : ¬ 4 ∣ 409) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 409 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 12, 12, 11, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_409 (hd : ¬ 4 ∣ 409) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 409 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 409 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 409 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_409 hd, rep2_409 hd, rep3_409 hd⟩
private theorem rep1_410 (hd : ¬ 4 ∣ 410) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 410 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 6, 7, 18, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_410 (hd : ¬ 4 ∣ 410) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 410 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨4, 9, 13, 12, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_410 (hd : ¬ 4 ∣ 410) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 410 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 12, 12, 11, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_410 (hd : ¬ 4 ∣ 410) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 410 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 410 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 410 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_410 hd, rep2_410 hd, rep3_410 hd⟩
private theorem rep1_411 (hd : ¬ 4 ∣ 411) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 411 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 5, 5, 19, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_411 (hd : ¬ 4 ∣ 411) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 411 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 5, 5, 19, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_411 (hd : ¬ 4 ∣ 411) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 411 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 5, 5, 19, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_411 (hd : ¬ 4 ∣ 411) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 411 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 411 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 411 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_411 hd, rep2_411 hd, rep3_411 hd⟩
private theorem rep1_412 (hd : ¬ 4 ∣ 412) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 412 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_412 (hd : ¬ 4 ∣ 412) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 412 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_412 (hd : ¬ 4 ∣ 412) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 412 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_412 (hd : ¬ 4 ∣ 412) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 412 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 412 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 412 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_412 hd, rep2_412 hd, rep3_412 hd⟩
private theorem rep1_413 (hd : ¬ 4 ∣ 413) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 413 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 0, 3, 20, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_413 (hd : ¬ 4 ∣ 413) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 413 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 12, 12, 11, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_413 (hd : ¬ 4 ∣ 413) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 413 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 12, 16, 3, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_413 (hd : ¬ 4 ∣ 413) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 413 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 413 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 413 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_413 hd, rep2_413 hd, rep3_413 hd⟩
private theorem rep1_414 (hd : ¬ 4 ∣ 414) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 414 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 2, 3, 20, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_414 (hd : ¬ 4 ∣ 414) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 414 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 4, 6, 19, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_414 (hd : ¬ 4 ∣ 414) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 414 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 4, 6, 19, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_414 (hd : ¬ 4 ∣ 414) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 414 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 414 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 414 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_414 hd, rep2_414 hd, rep3_414 hd⟩
private theorem rep1_415 (hd : ¬ 4 ∣ 415) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 415 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 13, 14, 7, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_415 (hd : ¬ 4 ∣ 415) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 415 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 5, 5, 19, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_415 (hd : ¬ 4 ∣ 415) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 415 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 11, 13, 11, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_415 (hd : ¬ 4 ∣ 415) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 415 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 415 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 415 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_415 hd, rep2_415 hd, rep3_415 hd⟩
private theorem rep1_416 (hd : ¬ 4 ∣ 416) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 416 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_416 (hd : ¬ 4 ∣ 416) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 416 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_416 (hd : ¬ 4 ∣ 416) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 416 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_416 (hd : ¬ 4 ∣ 416) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 416 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 416 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 416 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_416 hd, rep2_416 hd, rep3_416 hd⟩
private theorem rep1_417 (hd : ¬ 4 ∣ 417) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 417 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 8, 8, 17, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_417 (hd : ¬ 4 ∣ 417) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 417 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 8, 8, 17, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_417 (hd : ¬ 4 ∣ 417) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 417 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 8, 8, 17, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_417 (hd : ¬ 4 ∣ 417) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 417 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 417 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 417 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_417 hd, rep2_417 hd, rep3_417 hd⟩
private theorem rep1_418 (hd : ¬ 4 ∣ 418) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 418 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 3, 3, 20, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_418 (hd : ¬ 4 ∣ 418) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 418 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 3, 3, 20, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_418 (hd : ¬ 4 ∣ 418) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 418 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 3, 3, 20, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_418 (hd : ¬ 4 ∣ 418) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 418 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 418 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 418 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_418 hd, rep2_418 hd, rep3_418 hd⟩
private theorem rep1_419 (hd : ¬ 4 ∣ 419) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 419 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 13, 13, 9, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_419 (hd : ¬ 4 ∣ 419) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 419 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 13, 13, 9, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_419 (hd : ¬ 4 ∣ 419) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 419 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 13, 13, 9, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_419 (hd : ¬ 4 ∣ 419) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 419 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 419 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 419 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_419 hd, rep2_419 hd, rep3_419 hd⟩
private theorem rep1_420 (hd : ¬ 4 ∣ 420) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 420 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_420 (hd : ¬ 4 ∣ 420) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 420 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_420 (hd : ¬ 4 ∣ 420) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 420 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_420 (hd : ¬ 4 ∣ 420) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 420 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 420 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 420 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_420 hd, rep2_420 hd, rep3_420 hd⟩
private theorem rep1_421 (hd : ¬ 4 ∣ 421) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 421 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 2, 4, 20, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_421 (hd : ¬ 4 ∣ 421) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 421 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 2, 4, 20, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_421 (hd : ¬ 4 ∣ 421) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 421 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 2, 4, 20, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_421 (hd : ¬ 4 ∣ 421) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 421 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 421 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 421 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_421 hd, rep2_421 hd, rep3_421 hd⟩
private theorem rep1_422 (hd : ¬ 4 ∣ 422) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 422 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 7, 7, 18, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_422 (hd : ¬ 4 ∣ 422) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 422 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 7, 7, 18, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_422 (hd : ¬ 4 ∣ 422) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 422 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 7, 7, 18, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_422 (hd : ¬ 4 ∣ 422) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 422 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 422 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 422 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_422 hd, rep2_422 hd, rep3_422 hd⟩
private theorem rep1_423 (hd : ¬ 4 ∣ 423) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 423 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 5, 6, 19, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_423 (hd : ¬ 4 ∣ 423) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 423 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 3, 7, 19, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_423 (hd : ¬ 4 ∣ 423) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 423 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 7, 7, 18, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_423 (hd : ¬ 4 ∣ 423) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 423 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 423 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 423 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_423 hd, rep2_423 hd, rep3_423 hd⟩
private theorem rep1_424 (hd : ¬ 4 ∣ 424) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 424 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_424 (hd : ¬ 4 ∣ 424) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 424 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_424 (hd : ¬ 4 ∣ 424) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 424 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_424 (hd : ¬ 4 ∣ 424) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 424 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 424 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 424 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_424 hd, rep2_424 hd, rep3_424 hd⟩
private theorem rep1_425 (hd : ¬ 4 ∣ 425) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 425 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 10, 10, 15, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_425 (hd : ¬ 4 ∣ 425) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 425 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 10, 10, 15, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_425 (hd : ¬ 4 ∣ 425) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 425 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 10, 10, 15, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_425 (hd : ¬ 4 ∣ 425) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 425 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 425 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 425 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_425 hd, rep2_425 hd, rep3_425 hd⟩
private theorem rep1_426 (hd : ¬ 4 ∣ 426) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 426 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 3, 4, 20, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_426 (hd : ¬ 4 ∣ 426) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 426 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 7, 7, 18, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_426 (hd : ¬ 4 ∣ 426) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 426 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 10, 10, 15, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_426 (hd : ¬ 4 ∣ 426) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 426 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 426 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 426 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_426 hd, rep2_426 hd, rep3_426 hd⟩
private theorem rep1_427 (hd : ¬ 4 ∣ 427) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 427 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 7, 12, 15, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_427 (hd : ¬ 4 ∣ 427) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 427 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨5, 5, 11, 16, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_427 (hd : ¬ 4 ∣ 427) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 427 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨4, 1, 7, 19, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_427 (hd : ¬ 4 ∣ 427) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 427 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 427 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 427 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_427 hd, rep2_427 hd, rep3_427 hd⟩
private theorem rep1_428 (hd : ¬ 4 ∣ 428) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 428 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_428 (hd : ¬ 4 ∣ 428) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 428 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_428 (hd : ¬ 4 ∣ 428) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 428 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_428 (hd : ¬ 4 ∣ 428) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 428 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 428 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 428 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_428 hd, rep2_428 hd, rep3_428 hd⟩
private theorem rep1_429 (hd : ¬ 4 ∣ 429) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 429 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 6, 10, 17, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_429 (hd : ¬ 4 ∣ 429) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 429 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 6, 10, 17, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_429 (hd : ¬ 4 ∣ 429) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 429 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 14, 14, 6, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_429 (hd : ¬ 4 ∣ 429) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 429 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 429 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 429 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_429 hd, rep2_429 hd, rep3_429 hd⟩
private theorem rep1_430 (hd : ¬ 4 ∣ 430) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 430 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 13, 14, 8, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_430 (hd : ¬ 4 ∣ 430) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 430 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 1, 5, 20, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_430 (hd : ¬ 4 ∣ 430) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 430 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 1, 5, 20, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_430 (hd : ¬ 4 ∣ 430) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 430 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 430 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 430 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_430 hd, rep2_430 hd, rep3_430 hd⟩
private theorem rep1_431 (hd : ¬ 4 ∣ 431) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 431 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 13, 15, 6, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_431 (hd : ¬ 4 ∣ 431) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 431 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 13, 15, 6, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_431 (hd : ¬ 4 ∣ 431) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 431 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 13, 15, 6, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_431 (hd : ¬ 4 ∣ 431) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 431 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 431 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 431 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_431 hd, rep2_431 hd, rep3_431 hd⟩
private theorem rep1_432 (hd : ¬ 4 ∣ 432) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 432 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_432 (hd : ¬ 4 ∣ 432) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 432 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_432 (hd : ¬ 4 ∣ 432) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 432 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_432 (hd : ¬ 4 ∣ 432) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 432 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 432 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 432 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_432 hd, rep2_432 hd, rep3_432 hd⟩
private theorem rep1_433 (hd : ¬ 4 ∣ 433) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 433 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 6, 6, 19, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_433 (hd : ¬ 4 ∣ 433) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 433 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 6, 6, 19, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_433 (hd : ¬ 4 ∣ 433) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 433 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 6, 6, 19, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_433 (hd : ¬ 4 ∣ 433) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 433 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 433 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 433 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_433 hd, rep2_433 hd, rep3_433 hd⟩
private theorem rep1_434 (hd : ¬ 4 ∣ 434) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 434 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 5, 9, 18, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_434 (hd : ¬ 4 ∣ 434) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 434 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 5, 9, 18, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_434 (hd : ¬ 4 ∣ 434) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 434 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 6, 6, 19, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_434 (hd : ¬ 4 ∣ 434) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 434 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 434 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 434 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_434 hd, rep2_434 hd, rep3_434 hd⟩
private theorem rep1_435 (hd : ¬ 4 ∣ 435) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 435 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 3, 5, 20, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_435 (hd : ¬ 4 ∣ 435) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 435 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 3, 5, 20, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_435 (hd : ¬ 4 ∣ 435) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 435 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 3, 5, 20, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_435 (hd : ¬ 4 ∣ 435) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 435 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 435 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 435 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_435 hd, rep2_435 hd, rep3_435 hd⟩
private theorem rep1_436 (hd : ¬ 4 ∣ 436) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 436 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_436 (hd : ¬ 4 ∣ 436) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 436 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_436 (hd : ¬ 4 ∣ 436) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 436 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_436 (hd : ¬ 4 ∣ 436) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 436 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 436 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 436 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_436 hd, rep2_436 hd, rep3_436 hd⟩
private theorem rep1_437 (hd : ¬ 4 ∣ 437) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 437 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 8, 12, 15, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_437 (hd : ¬ 4 ∣ 437) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 437 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 6, 6, 19, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_437 (hd : ¬ 4 ∣ 437) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 437 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 8, 12, 15, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_437 (hd : ¬ 4 ∣ 437) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 437 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 437 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 437 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_437 hd, rep2_437 hd, rep3_437 hd⟩
private theorem rep1_438 (hd : ¬ 4 ∣ 438) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 438 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 11, 11, 14, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_438 (hd : ¬ 4 ∣ 438) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 438 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 11, 11, 14, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_438 (hd : ¬ 4 ∣ 438) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 438 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 11, 11, 14, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_438 (hd : ¬ 4 ∣ 438) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 438 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 438 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 438 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_438 hd, rep2_438 hd, rep3_438 hd⟩
private theorem rep1_439 (hd : ¬ 4 ∣ 439) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 439 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨5, 2, 11, 17, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_439 (hd : ¬ 4 ∣ 439) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 439 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨3, 13, 15, 6, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_439 (hd : ¬ 4 ∣ 439) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 439 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 11, 11, 14, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_439 (hd : ¬ 4 ∣ 439) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 439 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 439 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 439 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_439 hd, rep2_439 hd, rep3_439 hd⟩
private theorem rep1_440 (hd : ¬ 4 ∣ 440) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 440 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_440 (hd : ¬ 4 ∣ 440) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 440 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_440 (hd : ¬ 4 ∣ 440) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 440 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_440 (hd : ¬ 4 ∣ 440) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 440 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 440 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 440 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_440 hd, rep2_440 hd, rep3_440 hd⟩
private theorem rep1_441 (hd : ¬ 4 ∣ 441) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 441 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 0, 0, 21, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_441 (hd : ¬ 4 ∣ 441) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 441 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 0, 0, 21, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_441 (hd : ¬ 4 ∣ 441) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 441 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 0, 0, 21, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_441 (hd : ¬ 4 ∣ 441) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 441 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 441 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 441 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_441 hd, rep2_441 hd, rep3_441 hd⟩
private theorem rep1_442 (hd : ¬ 4 ∣ 442) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 442 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 4, 5, 20, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_442 (hd : ¬ 4 ∣ 442) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 442 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 11, 11, 14, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_442 (hd : ¬ 4 ∣ 442) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 442 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 0, 0, 21, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_442 (hd : ¬ 4 ∣ 442) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 442 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 442 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 442 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_442 hd, rep2_442 hd, rep3_442 hd⟩
private theorem rep1_443 (hd : ¬ 4 ∣ 443) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 443 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 1, 1, 21, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_443 (hd : ¬ 4 ∣ 443) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 443 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 1, 1, 21, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_443 (hd : ¬ 4 ∣ 443) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 443 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 1, 1, 21, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_443 (hd : ¬ 4 ∣ 443) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 443 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 443 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 443 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_443 hd, rep2_443 hd, rep3_443 hd⟩
private theorem rep1_444 (hd : ¬ 4 ∣ 444) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 444 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_444 (hd : ¬ 4 ∣ 444) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 444 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_444 (hd : ¬ 4 ∣ 444) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 444 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_444 (hd : ¬ 4 ∣ 444) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 444 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 444 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 444 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_444 hd, rep2_444 hd, rep3_444 hd⟩
private theorem rep1_445 (hd : ¬ 4 ∣ 445) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 445 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 4, 8, 19, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_445 (hd : ¬ 4 ∣ 445) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 445 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 0, 0, 21, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_445 (hd : ¬ 4 ∣ 445) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 445 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 4, 8, 19, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_445 (hd : ¬ 4 ∣ 445) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 445 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 445 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 445 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_445 hd, rep2_445 hd, rep3_445 hd⟩
private theorem rep1_446 (hd : ¬ 4 ∣ 446) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 446 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 0, 2, 21, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_446 (hd : ¬ 4 ∣ 446) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 446 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 0, 2, 21, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_446 (hd : ¬ 4 ∣ 446) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 446 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 0, 2, 21, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_446 (hd : ¬ 4 ∣ 446) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 446 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 446 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 446 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_446 hd, rep2_446 hd, rep3_446 hd⟩
private theorem rep1_447 (hd : ¬ 4 ∣ 447) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 447 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨1, 1, 2, 21, by norm_num, by norm_num, ?_⟩; right; exact ⟨0, by norm_num⟩
private theorem rep2_447 (hd : ¬ 4 ∣ 447) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 447 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 1, 1, 21, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem rep3_447 (hd : ¬ 4 ∣ 447) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 447 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨2, 13, 15, 7, by norm_num, by norm_num, ?_⟩; right; exact ⟨1, by norm_num⟩
private theorem exists_447 (hd : ¬ 4 ∣ 447) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 447 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 447 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 447 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_447 hd, rep2_447 hd, rep3_447 hd⟩
private theorem rep1_448 (hd : ¬ 4 ∣ 448) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 448 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep2_448 (hd : ¬ 4 ∣ 448) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 448 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem rep3_448 (hd : ¬ 4 ∣ 448) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 448 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact absurd (by decide) hd
private theorem exists_448 (hd : ¬ 4 ∣ 448) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 448 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 448 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 448 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_448 hd, rep2_448 hd, rep3_448 hd⟩
private theorem rep1_449 (hd : ¬ 4 ∣ 449) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 449 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 2, 2, 21, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_449 (hd : ¬ 4 ∣ 449) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 449 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 2, 2, 21, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_449 (hd : ¬ 4 ∣ 449) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 449 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 2, 2, 21, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_449 (hd : ¬ 4 ∣ 449) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 449 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 449 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 449 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_449 hd, rep2_449 hd, rep3_449 hd⟩
private theorem rep1_450 (hd : ¬ 4 ∣ 450) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 450 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 5, 5, 20, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep2_450 (hd : ¬ 4 ∣ 450) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 450 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 5, 5, 20, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem rep3_450 (hd : ¬ 4 ∣ 450) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 450 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by refine ⟨0, 5, 5, 20, by norm_num, by norm_num, ?_⟩; try (left; norm_num); try (right; norm_num)
private theorem exists_450 (hd : ¬ 4 ∣ 450) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 450 ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 450 ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = 450 ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) :=
  by exact ⟨rep1_450 hd, rep2_450 hd, rep3_450 hd⟩

private theorem block_301_325 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 325) (h0 : ¬ 4 ∣ n) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) := by
  interval_cases n
  · exact exists_301 h0
  · exact exists_302 h0
  · exact exists_303 h0
  · exact exists_304 h0
  · exact exists_305 h0
  · exact exists_306 h0
  · exact exists_307 h0
  · exact exists_308 h0
  · exact exists_309 h0
  · exact exists_310 h0
  · exact exists_311 h0
  · exact exists_312 h0
  · exact exists_313 h0
  · exact exists_314 h0
  · exact exists_315 h0
  · exact exists_316 h0
  · exact exists_317 h0
  · exact exists_318 h0
  · exact exists_319 h0
  · exact exists_320 h0
  · exact exists_321 h0
  · exact exists_322 h0
  · exact exists_323 h0
  · exact exists_324 h0
  · exact exists_325 h0
private theorem block_326_350 (n : ℕ) (hlo : 326 ≤ n) (hhi : n ≤ 350) (h0 : ¬ 4 ∣ n) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) := by
  interval_cases n
  · exact exists_326 h0
  · exact exists_327 h0
  · exact exists_328 h0
  · exact exists_329 h0
  · exact exists_330 h0
  · exact exists_331 h0
  · exact exists_332 h0
  · exact exists_333 h0
  · exact exists_334 h0
  · exact exists_335 h0
  · exact exists_336 h0
  · exact exists_337 h0
  · exact exists_338 h0
  · exact exists_339 h0
  · exact exists_340 h0
  · exact exists_341 h0
  · exact exists_342 h0
  · exact exists_343 h0
  · exact exists_344 h0
  · exact exists_345 h0
  · exact exists_346 h0
  · exact exists_347 h0
  · exact exists_348 h0
  · exact exists_349 h0
  · exact exists_350 h0
private theorem block_351_375 (n : ℕ) (hlo : 351 ≤ n) (hhi : n ≤ 375) (h0 : ¬ 4 ∣ n) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) := by
  interval_cases n
  · exact exists_351 h0
  · exact exists_352 h0
  · exact exists_353 h0
  · exact exists_354 h0
  · exact exists_355 h0
  · exact exists_356 h0
  · exact exists_357 h0
  · exact exists_358 h0
  · exact exists_359 h0
  · exact exists_360 h0
  · exact exists_361 h0
  · exact exists_362 h0
  · exact exists_363 h0
  · exact exists_364 h0
  · exact exists_365 h0
  · exact exists_366 h0
  · exact exists_367 h0
  · exact exists_368 h0
  · exact exists_369 h0
  · exact exists_370 h0
  · exact exists_371 h0
  · exact exists_372 h0
  · exact exists_373 h0
  · exact exists_374 h0
  · exact exists_375 h0
private theorem block_376_400 (n : ℕ) (hlo : 376 ≤ n) (hhi : n ≤ 400) (h0 : ¬ 4 ∣ n) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) := by
  interval_cases n
  · exact exists_376 h0
  · exact exists_377 h0
  · exact exists_378 h0
  · exact exists_379 h0
  · exact exists_380 h0
  · exact exists_381 h0
  · exact exists_382 h0
  · exact exists_383 h0
  · exact exists_384 h0
  · exact exists_385 h0
  · exact exists_386 h0
  · exact exists_387 h0
  · exact exists_388 h0
  · exact exists_389 h0
  · exact exists_390 h0
  · exact exists_391 h0
  · exact exists_392 h0
  · exact exists_393 h0
  · exact exists_394 h0
  · exact exists_395 h0
  · exact exists_396 h0
  · exact exists_397 h0
  · exact exists_398 h0
  · exact exists_399 h0
  · exact exists_400 h0
private theorem block_401_425 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 425) (h0 : ¬ 4 ∣ n) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) := by
  interval_cases n
  · exact exists_401 h0
  · exact exists_402 h0
  · exact exists_403 h0
  · exact exists_404 h0
  · exact exists_405 h0
  · exact exists_406 h0
  · exact exists_407 h0
  · exact exists_408 h0
  · exact exists_409 h0
  · exact exists_410 h0
  · exact exists_411 h0
  · exact exists_412 h0
  · exact exists_413 h0
  · exact exists_414 h0
  · exact exists_415 h0
  · exact exists_416 h0
  · exact exists_417 h0
  · exact exists_418 h0
  · exact exists_419 h0
  · exact exists_420 h0
  · exact exists_421 h0
  · exact exists_422 h0
  · exact exists_423 h0
  · exact exists_424 h0
  · exact exists_425 h0
private theorem block_426_450 (n : ℕ) (hlo : 426 ≤ n) (hhi : n ≤ 450) (h0 : ¬ 4 ∣ n) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) := by
  interval_cases n
  · exact exists_426 h0
  · exact exists_427 h0
  · exact exists_428 h0
  · exact exists_429 h0
  · exact exists_430 h0
  · exact exists_431 h0
  · exact exists_432 h0
  · exact exists_433 h0
  · exact exists_434 h0
  · exact exists_435 h0
  · exact exists_436 h0
  · exact exists_437 h0
  · exact exists_438 h0
  · exact exists_439 h0
  · exact exists_440 h0
  · exact exists_441 h0
  · exact exists_442 h0
  · exact exists_443 h0
  · exact exists_444 h0
  · exact exists_445 h0
  · exact exists_446 h0
  · exact exists_447 h0
  · exact exists_448 h0
  · exact exists_449 h0
  · exact exists_450 h0

private theorem of_range (n : ℕ) (hlo : 301 ≤ n) (hN : n ≤ 450) (h0 : ¬ 4 ∣ n) :
    (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) := by
  rcases Nat.lt_or_ge n 326 with h326 | h326
  · exact block_301_325 n hlo (Nat.lt_succ_iff.mp h326) h0
  rcases Nat.lt_or_ge n 351 with h351 | h351
  · exact block_326_350 n h326 (Nat.lt_succ_iff.mp h351) h0
  rcases Nat.lt_or_ge n 376 with h376 | h376
  · exact block_351_375 n h351 (Nat.lt_succ_iff.mp h376) h0
  rcases Nat.lt_or_ge n 401 with h401 | h401
  · exact block_376_400 n h376 (Nat.lt_succ_iff.mp h401) h0
  rcases Nat.lt_or_ge n 426 with h426 | h426
  · exact block_401_425 n h401 (Nat.lt_succ_iff.mp h426) h0
  exact block_426_450 n h426 hN h0

def H1 : Prop := ∀ n : ℕ, 300 < n → n ≤ 450 → ¬ 4 ∣ n → (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j))

def H2 : Prop := ∀ n : ℕ, 450 < n → ¬ 4 ∣ n → (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((1 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((1 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((2 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((2 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j)) ∧ (∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      (((4 : ℕ) : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, ((4 : ℕ) : ℤ) * (2 * x + y - z) = 8 ^ j))

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 301 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a284343_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 450
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a284343_R1_H2_R1_H2_R1
