import OMAReductions.R_oeis_a085068_R1_H2_R1_H3_R1
import Mathlib

/-!
  Threshold split for H2 of oeis-a085068.R1.H2.R1.H3.R1 at t = 9.
  For every t ≤ 9, we exhibit k ≥ 1 and m : ℤ such that step^[k] (729 * t + 140) = m.
  The leftover is every t > 9.
-/

namespace OMA.R_oeis_a085068_R1_H2_R1_H3_R1_H2_R1

private lemma step_of_ceil {x y : ℚ} {c : ℤ}
    (h1 : (c : ℚ) - 1 < x) (h2 : x ≤ (c : ℚ)) (h3 : (4 / 3 : ℚ) * (c : ℚ) = y) :
    OMA.S_oeis_a085068.step x = y := by
  rw [OMA.S_oeis_a085068.step, Int.ceil_eq_iff.mpr ⟨h1, h2⟩, h3]

private theorem exists_0 : ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((729 * 0 + 140 : ℕ) : ℚ) = (m : ℚ) := by
  refine ⟨8, by norm_num, 1412, ?_⟩
  rw [show ((729 * 0 + 140 : ℕ) : ℚ) = (140 : ℚ) by norm_num]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 140) (y := (560 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 187) (y := (748 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 250) (y := (1000 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 334) (y := (1336 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 446) (y := (1784 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 595) (y := (2380 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 794) (y := (3176 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 1059) (y := (1412 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  norm_num
private theorem exists_1 : ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((729 * 1 + 140 : ℕ) : ℚ) = (m : ℚ) := by
  refine ⟨7, by norm_num, 6520, ?_⟩
  rw [show ((729 * 1 + 140 : ℕ) : ℚ) = (869 : ℚ) by norm_num]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 869) (y := (3476 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 1159) (y := (4636 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 1546) (y := (6184 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 2062) (y := (8248 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 2750) (y := (11000 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 3667) (y := (14668 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 4890) (y := (6520 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  norm_num
private theorem exists_2 : ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((729 * 2 + 140 : ℕ) : ℚ) = (m : ℚ) := by
  refine ⟨8, by norm_num, 15976, ?_⟩
  rw [show ((729 * 2 + 140 : ℕ) : ℚ) = (1598 : ℚ) by norm_num]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 1598) (y := (6392 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 2131) (y := (8524 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 2842) (y := (11368 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 3790) (y := (15160 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 5054) (y := (20216 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 6739) (y := (26956 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 8986) (y := (35944 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 11982) (y := (15976 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  norm_num
private theorem exists_3 : ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((729 * 3 + 140 : ℕ) : ℚ) = (m : ℚ) := by
  refine ⟨10, by norm_num, 41348, ?_⟩
  rw [show ((729 * 3 + 140 : ℕ) : ℚ) = (2327 : ℚ) by norm_num]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 2327) (y := (9308 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 3103) (y := (12412 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 4138) (y := (16552 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 5518) (y := (22072 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 7358) (y := (29432 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 9811) (y := (39244 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 13082) (y := (52328 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 17443) (y := (69772 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 23258) (y := (93032 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 31011) (y := (41348 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  norm_num
private theorem exists_4 : ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((729 * 4 + 140 : ℕ) : ℚ) = (m : ℚ) := by
  refine ⟨7, by norm_num, 22904, ?_⟩
  rw [show ((729 * 4 + 140 : ℕ) : ℚ) = (3056 : ℚ) by norm_num]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 3056) (y := (12224 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 4075) (y := (16300 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 5434) (y := (21736 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 7246) (y := (28984 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 9662) (y := (38648 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 12883) (y := (51532 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 17178) (y := (22904 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  norm_num
private theorem exists_5 : ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((729 * 5 + 140 : ℕ) : ℚ) = (m : ℚ) := by
  refine ⟨10, by norm_num, 67240, ?_⟩
  rw [show ((729 * 5 + 140 : ℕ) : ℚ) = (3785 : ℚ) by norm_num]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 3785) (y := (15140 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 5047) (y := (20188 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 6730) (y := (26920 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 8974) (y := (35896 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 11966) (y := (47864 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 15955) (y := (63820 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 21274) (y := (85096 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 28366) (y := (113464 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 37822) (y := (151288 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 50430) (y := (67240 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  norm_num
private theorem exists_6 : ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((729 * 6 + 140 : ℕ) : ℚ) = (m : ℚ) := by
  refine ⟨10, by norm_num, 80184, ?_⟩
  rw [show ((729 * 6 + 140 : ℕ) : ℚ) = (4514 : ℚ) by norm_num]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 4514) (y := (18056 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 6019) (y := (24076 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 8026) (y := (32104 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 10702) (y := (42808 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 14270) (y := (57080 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 19027) (y := (76108 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 25370) (y := (101480 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 33827) (y := (135308 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 45103) (y := (180412 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 60138) (y := (80184 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  norm_num
private theorem exists_7 : ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((729 * 7 + 140 : ℕ) : ℚ) = (m : ℚ) := by
  refine ⟨7, by norm_num, 39288, ?_⟩
  rw [show ((729 * 7 + 140 : ℕ) : ℚ) = (5243 : ℚ) by norm_num]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 5243) (y := (20972 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 6991) (y := (27964 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 9322) (y := (37288 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 12430) (y := (49720 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 16574) (y := (66296 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 22099) (y := (88396 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 29466) (y := (39288 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  norm_num
private theorem exists_8 : ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((729 * 8 + 140 : ℕ) : ℚ) = (m : ℚ) := by
  refine ⟨9, by norm_num, 79556, ?_⟩
  rw [show ((729 * 8 + 140 : ℕ) : ℚ) = (5972 : ℚ) by norm_num]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 5972) (y := (23888 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 7963) (y := (31852 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 10618) (y := (42472 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 14158) (y := (56632 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 18878) (y := (75512 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 25171) (y := (100684 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 33562) (y := (134248 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 44750) (y := (179000 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 59667) (y := (79556 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  norm_num
private theorem exists_9 : ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((729 * 9 + 140 : ℕ) : ℚ) = (m : ℚ) := by
  refine ⟨8, by norm_num, 66948, ?_⟩
  rw [show ((729 * 9 + 140 : ℕ) : ℚ) = (6701 : ℚ) by norm_num]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 6701) (y := (26804 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 8935) (y := (35740 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 11914) (y := (47656 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 15886) (y := (63544 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 21182) (y := (84728 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 28243) (y := (112972 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 37658) (y := (150632 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 50211) (y := (66948 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

def H1 : Prop := ∀ t : ℕ, t ≤ 9 → ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((729 * t + 140 : ℕ) : ℚ) = (m : ℚ)

def H2 : Prop := ∀ t : ℕ, 9 < t → ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((729 * t + 140 : ℕ) : ℚ) = (m : ℚ)

theorem H1_holds : H1 := by
  intro t ht
  interval_cases t
  · exact exists_0
  · exact exists_1
  · exact exists_2
  · exact exists_3
  · exact exists_4
  · exact exists_5
  · exact exists_6
  · exact exists_7
  · exact exists_8
  · exact exists_9

theorem main : H1 → H2 → OMA.R_oeis_a085068_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 t
  rcases Nat.lt_or_ge 9 t with h | h
  · exact h2 t h
  · exact h1 t h

end OMA.R_oeis_a085068_R1_H2_R1_H3_R1_H2_R1
