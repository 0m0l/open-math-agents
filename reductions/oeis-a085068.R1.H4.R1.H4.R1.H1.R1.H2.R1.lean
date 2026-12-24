import OMAReductions.R_oeis_a085068_R1_H4_R1_H4_R1_H1_R1
import Mathlib

/-!
  Threshold split for H2 of oeis-a085068.R1.H4.R1.H4.R1.H1.R1 at s = 9.
  For every s ≤ 9, we exhibit k ≥ 1 and m : ℤ such that step^[k] (6561 * s + 3077) = m.
  The leftover is every s > 9.
-/

namespace OMA.R_oeis_a085068_R1_H4_R1_H4_R1_H1_R1_H2_R1

private lemma step_of_ceil {x y : ℚ} {c : ℤ}
    (h1 : (c : ℚ) - 1 < x) (h2 : x ≤ (c : ℚ)) (h3 : (4 / 3 : ℚ) * (c : ℚ) = y) :
    OMA.S_oeis_a085068.step x = y := by
  rw [OMA.S_oeis_a085068.step, Int.ceil_eq_iff.mpr ⟨h1, h2⟩, h3]

private theorem exists_0 : ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((6561 * 0 + 3077 : ℕ) : ℚ) = (m : ℚ) := by
  refine ⟨10, by norm_num, 54660, ?_⟩
  rw [show ((6561 * 0 + 3077 : ℕ) : ℚ) = (3077 : ℚ) by norm_num]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 3077) (y := (12308 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 4103) (y := (16412 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 5471) (y := (21884 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 7295) (y := (29180 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 9727) (y := (38908 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 12970) (y := (51880 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 17294) (y := (69176 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 23059) (y := (92236 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 30746) (y := (122984 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 40995) (y := (54660 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  norm_num
private theorem exists_1 : ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((6561 * 1 + 3077 : ℕ) : ℚ) = (m : ℚ) := by
  refine ⟨9, by norm_num, 128376, ?_⟩
  rw [show ((6561 * 1 + 3077 : ℕ) : ℚ) = (9638 : ℚ) by norm_num]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 9638) (y := (38552 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 12851) (y := (51404 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 17135) (y := (68540 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 22847) (y := (91388 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 30463) (y := (121852 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 40618) (y := (162472 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 54158) (y := (216632 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 72211) (y := (288844 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 96282) (y := (128376 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  norm_num
private theorem exists_2 : ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((6561 * 2 + 3077 : ℕ) : ℚ) = (m : ℚ) := by
  refine ⟨12, by norm_num, 511428, ?_⟩
  rw [show ((6561 * 2 + 3077 : ℕ) : ℚ) = (16199 : ℚ) by norm_num]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 16199) (y := (64796 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 21599) (y := (86396 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 28799) (y := (115196 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 38399) (y := (153596 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 51199) (y := (204796 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 68266) (y := (273064 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 91022) (y := (364088 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 121363) (y := (485452 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 161818) (y := (647272 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 215758) (y := (863032 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 287678) (y := (1150712 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 383571) (y := (511428 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  norm_num
private theorem exists_3 : ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((6561 * 3 + 3077 : ℕ) : ℚ) = (m : ℚ) := by
  refine ⟨13, by norm_num, 958072, ?_⟩
  rw [show ((6561 * 3 + 3077 : ℕ) : ℚ) = (22760 : ℚ) by norm_num]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 22760) (y := (91040 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 30347) (y := (121388 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 40463) (y := (161852 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 53951) (y := (215804 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 71935) (y := (287740 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 95914) (y := (383656 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 127886) (y := (511544 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 170515) (y := (682060 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 227354) (y := (909416 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 303139) (y := (1212556 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 404186) (y := (1616744 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 538915) (y := (2155660 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 718554) (y := (958072 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  norm_num
private theorem exists_4 : ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((6561 * 4 + 3077 : ℕ) : ℚ) = (m : ℚ) := by
  refine ⟨9, by norm_num, 390520, ?_⟩
  rw [show ((6561 * 4 + 3077 : ℕ) : ℚ) = (29321 : ℚ) by norm_num]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 29321) (y := (117284 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 39095) (y := (156380 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 52127) (y := (208508 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 69503) (y := (278012 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 92671) (y := (370684 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 123562) (y := (494248 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 164750) (y := (659000 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 219667) (y := (878668 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 292890) (y := (390520 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  norm_num
private theorem exists_5 : ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((6561 * 5 + 3077 : ℕ) : ℚ) = (m : ℚ) := by
  refine ⟨11, by norm_num, 849604, ?_⟩
  rw [show ((6561 * 5 + 3077 : ℕ) : ℚ) = (35882 : ℚ) by norm_num]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 35882) (y := (143528 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 47843) (y := (191372 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 63791) (y := (255164 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 85055) (y := (340220 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 113407) (y := (453628 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 151210) (y := (604840 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 201614) (y := (806456 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 268819) (y := (1075276 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 358426) (y := (1433704 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 477902) (y := (1911608 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 637203) (y := (849604 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  norm_num
private theorem exists_6 : ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((6561 * 6 + 3077 : ℕ) : ℚ) = (m : ℚ) := by
  refine ⟨11, by norm_num, 1004948, ?_⟩
  rw [show ((6561 * 6 + 3077 : ℕ) : ℚ) = (42443 : ℚ) by norm_num]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 42443) (y := (169772 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 56591) (y := (226364 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 75455) (y := (301820 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 100607) (y := (402428 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 134143) (y := (536572 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 178858) (y := (715432 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 238478) (y := (953912 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 317971) (y := (1271884 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 423962) (y := (1695848 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 565283) (y := (2261132 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 753711) (y := (1004948 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  norm_num
private theorem exists_7 : ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((6561 * 7 + 3077 : ℕ) : ℚ) = (m : ℚ) := by
  refine ⟨9, by norm_num, 652664, ?_⟩
  rw [show ((6561 * 7 + 3077 : ℕ) : ℚ) = (49004 : ℚ) by norm_num]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 49004) (y := (196016 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 65339) (y := (261356 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 87119) (y := (348476 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 116159) (y := (464636 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 154879) (y := (619516 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 206506) (y := (826024 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 275342) (y := (1101368 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 367123) (y := (1468492 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 489498) (y := (652664 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  norm_num
private theorem exists_8 : ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((6561 * 8 + 3077 : ℕ) : ℚ) = (m : ℚ) := by
  refine ⟨10, by norm_num, 986728, ?_⟩
  rw [show ((6561 * 8 + 3077 : ℕ) : ℚ) = (55565 : ℚ) by norm_num]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 55565) (y := (222260 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 74087) (y := (296348 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 98783) (y := (395132 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 131711) (y := (526844 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 175615) (y := (702460 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 234154) (y := (936616 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 312206) (y := (1248824 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 416275) (y := (1665100 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 555034) (y := (2220136 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 740046) (y := (986728 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  norm_num
private theorem exists_9 : ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((6561 * 9 + 3077 : ℕ) : ℚ) = (m : ℚ) := by
  refine ⟨10, by norm_num, 1103236, ?_⟩
  rw [show ((6561 * 9 + 3077 : ℕ) : ℚ) = (62126 : ℚ) by norm_num]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 62126) (y := (248504 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 82835) (y := (331340 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 110447) (y := (441788 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 147263) (y := (589052 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 196351) (y := (785404 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 261802) (y := (1047208 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 349070) (y := (1396280 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 465427) (y := (1861708 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 620570) (y := (2482280 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 827427) (y := (1103236 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

def H1 : Prop := ∀ s : ℕ, s ≤ 9 → ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((6561 * s + 3077 : ℕ) : ℚ) = (m : ℚ)

def H2 : Prop := ∀ s : ℕ, 9 < s → ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((6561 * s + 3077 : ℕ) : ℚ) = (m : ℚ)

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

theorem main : H1 → H2 → OMA.R_oeis_a085068_R1_H4_R1_H4_R1_H1_R1.H2 := by
  intro h1 h2 s
  rcases Nat.lt_or_ge 9 s with h | h
  · exact h2 s h
  · exact h1 s h

end OMA.R_oeis_a085068_R1_H4_R1_H4_R1_H1_R1_H2_R1
