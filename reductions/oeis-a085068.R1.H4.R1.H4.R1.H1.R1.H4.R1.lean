import OMAReductions.R_oeis_a085068_R1_H4_R1_H4_R1_H1_R1
import Mathlib

/-!
  Threshold split for H4 of oeis-a085068.R1.H4.R1.H4.R1.H1.R1 at s = 9.
  For every s ≤ 9, we exhibit k ≥ 1 and m : ℤ such that step^[k] (6561 * s + 5264) = m.
  The leftover is every s > 9.
-/

namespace OMA.R_oeis_a085068_R1_H4_R1_H4_R1_H1_R1_H4_R1

private lemma step_of_ceil {x y : ℚ} {c : ℤ}
    (h1 : (c : ℚ) - 1 < x) (h2 : x ≤ (c : ℚ)) (h3 : (4 / 3 : ℚ) * (c : ℚ) = y) :
    OMA.S_oeis_a085068.step x = y := by
  rw [OMA.S_oeis_a085068.step, Int.ceil_eq_iff.mpr ⟨h1, h2⟩, h3]

private theorem exists_0 : ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((6561 * 0 + 5264 : ℕ) : ℚ) = (m : ℚ) := by
  refine ⟨10, by norm_num, 93496, ?_⟩
  rw [show ((6561 * 0 + 5264 : ℕ) : ℚ) = (5264 : ℚ) by norm_num]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 5264) (y := (21056 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 7019) (y := (28076 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 9359) (y := (37436 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 12479) (y := (49916 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 16639) (y := (66556 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 22186) (y := (88744 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 29582) (y := (118328 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 39443) (y := (157772 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 52591) (y := (210364 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 70122) (y := (93496 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  norm_num
private theorem exists_1 : ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((6561 * 1 + 5264 : ℕ) : ℚ) = (m : ℚ) := by
  refine ⟨10, by norm_num, 210004, ?_⟩
  rw [show ((6561 * 1 + 5264 : ℕ) : ℚ) = (11825 : ℚ) by norm_num]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 11825) (y := (47300 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 15767) (y := (63068 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 21023) (y := (84092 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 28031) (y := (112124 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 37375) (y := (149500 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 49834) (y := (199336 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 66446) (y := (265784 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 88595) (y := (354380 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 118127) (y := (472508 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 157503) (y := (210004 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  norm_num
private theorem exists_2 : ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((6561 * 2 + 5264 : ℕ) : ℚ) = (m : ℚ) := by
  refine ⟨9, by norm_num, 244884, ?_⟩
  rw [show ((6561 * 2 + 5264 : ℕ) : ℚ) = (18386 : ℚ) by norm_num]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 18386) (y := (73544 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 24515) (y := (98060 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 32687) (y := (130748 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 43583) (y := (174332 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 58111) (y := (232444 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 77482) (y := (309928 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 103310) (y := (413240 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 137747) (y := (550988 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 183663) (y := (244884 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  norm_num
private theorem exists_3 : ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((6561 * 3 + 5264 : ℕ) : ℚ) = (m : ℚ) := by
  refine ⟨11, by norm_num, 590696, ?_⟩
  rw [show ((6561 * 3 + 5264 : ℕ) : ℚ) = (24947 : ℚ) by norm_num]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 24947) (y := (99788 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 33263) (y := (133052 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 44351) (y := (177404 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 59135) (y := (236540 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 78847) (y := (315388 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 105130) (y := (420520 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 140174) (y := (560696 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 186899) (y := (747596 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 249199) (y := (996796 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 332266) (y := (1329064 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 443022) (y := (590696 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  norm_num
private theorem exists_4 : ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((6561 * 4 + 5264 : ℕ) : ℚ) = (m : ℚ) := by
  refine ⟨11, by norm_num, 746040, ?_⟩
  rw [show ((6561 * 4 + 5264 : ℕ) : ℚ) = (31508 : ℚ) by norm_num]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 31508) (y := (126032 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 42011) (y := (168044 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 56015) (y := (224060 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 74687) (y := (298748 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 99583) (y := (398332 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 132778) (y := (531112 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 177038) (y := (708152 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 236051) (y := (944204 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 314735) (y := (1258940 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 419647) (y := (1678588 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 559530) (y := (746040 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  norm_num
private theorem exists_5 : ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((6561 * 5 + 5264 : ℕ) : ℚ) = (m : ℚ) := by
  refine ⟨9, by norm_num, 507028, ?_⟩
  rw [show ((6561 * 5 + 5264 : ℕ) : ℚ) = (38069 : ℚ) by norm_num]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 38069) (y := (152276 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 50759) (y := (203036 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 67679) (y := (270716 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 90239) (y := (360956 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 120319) (y := (481276 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 160426) (y := (641704 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 213902) (y := (855608 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 285203) (y := (1140812 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 380271) (y := (507028 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  norm_num
private theorem exists_6 : ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((6561 * 6 + 5264 : ℕ) : ℚ) = (m : ℚ) := by
  refine ⟨13, by norm_num, 1878632, ?_⟩
  rw [show ((6561 * 6 + 5264 : ℕ) : ℚ) = (44630 : ℚ) by norm_num]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 44630) (y := (178520 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 59507) (y := (238028 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 79343) (y := (317372 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 105791) (y := (423164 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 141055) (y := (564220 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 188074) (y := (752296 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 250766) (y := (1003064 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 334355) (y := (1337420 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 445807) (y := (1783228 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 594410) (y := (2377640 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 792547) (y := (3170188 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 1056730) (y := (4226920 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 1408974) (y := (1878632 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  norm_num
private theorem exists_7 : ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((6561 * 7 + 5264 : ℕ) : ℚ) = (m : ℚ) := by
  refine ⟨17, by norm_num, 6810232, ?_⟩
  rw [show ((6561 * 7 + 5264 : ℕ) : ℚ) = (51191 : ℚ) by norm_num]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 51191) (y := (204764 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 68255) (y := (273020 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 91007) (y := (364028 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 121343) (y := (485372 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 161791) (y := (647164 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 215722) (y := (862888 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 287630) (y := (1150520 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 383507) (y := (1534028 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 511343) (y := (2045372 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 681791) (y := (2727164 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 909055) (y := (3636220 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 1212074) (y := (4848296 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 1616099) (y := (6464396 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 2154799) (y := (8619196 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 2873066) (y := (11492264 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 3830755) (y := (15323020 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 5107674) (y := (6810232 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  norm_num
private theorem exists_8 : ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((6561 * 8 + 5264 : ℕ) : ℚ) = (m : ℚ) := by
  refine ⟨9, by norm_num, 769172, ?_⟩
  rw [show ((6561 * 8 + 5264 : ℕ) : ℚ) = (57752 : ℚ) by norm_num]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 57752) (y := (231008 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 77003) (y := (308012 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 102671) (y := (410684 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 136895) (y := (547580 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 182527) (y := (730108 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 243370) (y := (973480 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 324494) (y := (1297976 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 432659) (y := (1730636 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 576879) (y := (769172 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  norm_num
private theorem exists_9 : ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((6561 * 9 + 5264 : ℕ) : ℚ) = (m : ℚ) := by
  refine ⟨10, by norm_num, 1142072, ?_⟩
  rw [show ((6561 * 9 + 5264 : ℕ) : ℚ) = (64313 : ℚ) by norm_num]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 64313) (y := (257252 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 85751) (y := (343004 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 114335) (y := (457340 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 152447) (y := (609788 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 203263) (y := (813052 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 271018) (y := (1084072 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 361358) (y := (1445432 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 481811) (y := (1927244 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 642415) (y := (2569660 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 856554) (y := (1142072 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

def H1 : Prop := ∀ s : ℕ, s ≤ 9 → ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((6561 * s + 5264 : ℕ) : ℚ) = (m : ℚ)

def H2 : Prop := ∀ s : ℕ, 9 < s → ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((6561 * s + 5264 : ℕ) : ℚ) = (m : ℚ)

theorem H1_holds : H1 := by
  intro s hs
  interval_cases s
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

theorem main : H1 → H2 → OMA.R_oeis_a085068_R1_H4_R1_H4_R1_H1_R1.H4 := by
  intro h1 h2 s
  rcases Nat.lt_or_ge 9 s with h | h
  · exact h2 s h
  · exact h1 s h

end OMA.R_oeis_a085068_R1_H4_R1_H4_R1_H1_R1_H4_R1
