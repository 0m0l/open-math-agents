import OMAReductions.R_oeis_a085068_R1_H4_R1_H4_R1
import Mathlib

/-!
  Threshold split for H2 of oeis-a085068.R1.H4.R1.H4.R1 at t = 9.
  For every t ≤ 9, we exhibit k ≥ 1 and m : ℤ such that step^[k] (729 * t + 404) = m.
  The leftover is every t > 9.
-/

namespace OMA.R_oeis_a085068_R1_H4_R1_H4_R1_H2_R1

private lemma step_of_ceil {x y : ℚ} {c : ℤ}
    (h1 : (c : ℚ) - 1 < x) (h2 : x ≤ (c : ℚ)) (h3 : (4 / 3 : ℚ) * (c : ℚ) = y) :
    OMA.S_oeis_a085068.step x = y := by
  rw [OMA.S_oeis_a085068.step, Int.ceil_eq_iff.mpr ⟨h1, h2⟩, h3]

private theorem exists_0 : ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((729 * 0 + 404 : ℕ) : ℚ) = (m : ℚ) := by
  refine ⟨11, by norm_num, 9592, ?_⟩
  rw [show ((729 * 0 + 404 : ℕ) : ℚ) = (404 : ℚ) by norm_num]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 404) (y := (1616 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 539) (y := (2156 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 719) (y := (2876 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 959) (y := (3836 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 1279) (y := (5116 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 1706) (y := (6824 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 2275) (y := (9100 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 3034) (y := (12136 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 4046) (y := (16184 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 5395) (y := (21580 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 7194) (y := (9592 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  norm_num
private theorem exists_1 : ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((729 * 1 + 404 : ℕ) : ℚ) = (m : ℚ) := by
  refine ⟨13, by norm_num, 47736, ?_⟩
  rw [show ((729 * 1 + 404 : ℕ) : ℚ) = (1133 : ℚ) by norm_num]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 1133) (y := (4532 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 1511) (y := (6044 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 2015) (y := (8060 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 2687) (y := (10748 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 3583) (y := (14332 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 4778) (y := (19112 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 6371) (y := (25484 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 8495) (y := (33980 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 11327) (y := (45308 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 15103) (y := (60412 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 20138) (y := (80552 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 26851) (y := (107404 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 35802) (y := (47736 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  norm_num
private theorem exists_2 : ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((729 * 2 + 404 : ℕ) : ℚ) = (m : ℚ) := by
  refine ⟨7, by norm_num, 13956, ?_⟩
  rw [show ((729 * 2 + 404 : ℕ) : ℚ) = (1862 : ℚ) by norm_num]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 1862) (y := (7448 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 2483) (y := (9932 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 3311) (y := (13244 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 4415) (y := (17660 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 5887) (y := (23548 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 7850) (y := (31400 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 10467) (y := (13956 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  norm_num
private theorem exists_3 : ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((729 * 3 + 404 : ℕ) : ℚ) = (m : ℚ) := by
  refine ⟨12, by norm_num, 81832, ?_⟩
  rw [show ((729 * 3 + 404 : ℕ) : ℚ) = (2591 : ℚ) by norm_num]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 2591) (y := (10364 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 3455) (y := (13820 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 4607) (y := (18428 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 6143) (y := (24572 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 8191) (y := (32764 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 10922) (y := (43688 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 14563) (y := (58252 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 19418) (y := (77672 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 25891) (y := (103564 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 34522) (y := (138088 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 46030) (y := (184120 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 61374) (y := (81832 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  norm_num
private theorem exists_4 : ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((729 * 4 + 404 : ℕ) : ℚ) = (m : ℚ) := by
  refine ⟨8, by norm_num, 33172, ?_⟩
  rw [show ((729 * 4 + 404 : ℕ) : ℚ) = (3320 : ℚ) by norm_num]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 3320) (y := (13280 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 4427) (y := (17708 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 5903) (y := (23612 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 7871) (y := (31484 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 10495) (y := (41980 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 13994) (y := (55976 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 18659) (y := (74636 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 24879) (y := (33172 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  norm_num
private theorem exists_5 : ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((729 * 5 + 404 : ℕ) : ℚ) = (m : ℚ) := by
  refine ⟨7, by norm_num, 30340, ?_⟩
  rw [show ((729 * 5 + 404 : ℕ) : ℚ) = (4049 : ℚ) by norm_num]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 4049) (y := (16196 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 5399) (y := (21596 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 7199) (y := (28796 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 9599) (y := (38396 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 12799) (y := (51196 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 17066) (y := (68264 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 22755) (y := (30340 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  norm_num
private theorem exists_6 : ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((729 * 6 + 404 : ℕ) : ℚ) = (m : ℚ) := by
  refine ⟨8, by norm_num, 47736, ?_⟩
  rw [show ((729 * 6 + 404 : ℕ) : ℚ) = (4778 : ℚ) by norm_num]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 4778) (y := (19112 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 6371) (y := (25484 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 8495) (y := (33980 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 11327) (y := (45308 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 15103) (y := (60412 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 20138) (y := (80552 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 26851) (y := (107404 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 35802) (y := (47736 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  norm_num
private theorem exists_7 : ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((729 * 7 + 404 : ℕ) : ℚ) = (m : ℚ) := by
  refine ⟨16, by norm_num, 549572, ?_⟩
  rw [show ((729 * 7 + 404 : ℕ) : ℚ) = (5507 : ℚ) by norm_num]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 5507) (y := (22028 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 7343) (y := (29372 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 9791) (y := (39164 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 13055) (y := (52220 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 17407) (y := (69628 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 23210) (y := (92840 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 30947) (y := (123788 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 41263) (y := (165052 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 55018) (y := (220072 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 73358) (y := (293432 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 97811) (y := (391244 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 130415) (y := (521660 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 173887) (y := (695548 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 231850) (y := (927400 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 309134) (y := (1236536 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 412179) (y := (549572 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  norm_num
private theorem exists_8 : ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((729 * 8 + 404 : ℕ) : ℚ) = (m : ℚ) := by
  refine ⟨7, by norm_num, 46724, ?_⟩
  rw [show ((729 * 8 + 404 : ℕ) : ℚ) = (6236 : ℚ) by norm_num]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 6236) (y := (24944 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 8315) (y := (33260 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 11087) (y := (44348 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 14783) (y := (59132 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 19711) (y := (78844 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 26282) (y := (105128 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 35043) (y := (46724 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  norm_num
private theorem exists_9 : ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((729 * 9 + 404 : ℕ) : ℚ) = (m : ℚ) := by
  refine ⟨9, by norm_num, 92776, ?_⟩
  rw [show ((729 * 9 + 404 : ℕ) : ℚ) = (6965 : ℚ) by norm_num]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 6965) (y := (27860 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 9287) (y := (37148 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 12383) (y := (49532 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 16511) (y := (66044 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 22015) (y := (88060 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 29354) (y := (117416 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 39139) (y := (156556 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 52186) (y := (208744 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 69582) (y := (92776 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

def H1 : Prop := ∀ t : ℕ, t ≤ 9 → ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((729 * t + 404 : ℕ) : ℚ) = (m : ℚ)

def H2 : Prop := ∀ t : ℕ, 9 < t → ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((729 * t + 404 : ℕ) : ℚ) = (m : ℚ)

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

theorem main : H1 → H2 → OMA.R_oeis_a085068_R1_H4_R1_H4_R1.H2 := by
  intro h1 h2 t
  rcases Nat.lt_or_ge 9 t with h | h
  · exact h2 t h
  · exact h1 t h

end OMA.R_oeis_a085068_R1_H4_R1_H4_R1_H2_R1
