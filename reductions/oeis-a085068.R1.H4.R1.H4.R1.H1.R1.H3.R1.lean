import OMAReductions.R_oeis_a085068_R1_H4_R1_H4_R1_H1_R1
import Mathlib

/-!
  Threshold split for H3 of oeis-a085068.R1.H4.R1.H4.R1.H1.R1 at s = 9.
  For every s ≤ 9, we exhibit k ≥ 1 and m : ℤ such that step^[k] (6561 * s + 4535) = m.
  The leftover is every s > 9.
-/

namespace OMA.R_oeis_a085068_R1_H4_R1_H4_R1_H1_R1_H3_R1

private lemma step_of_ceil {x y : ℚ} {c : ℤ}
    (h1 : (c : ℚ) - 1 < x) (h2 : x ≤ (c : ℚ)) (h3 : (4 / 3 : ℚ) * (c : ℚ) = y) :
    OMA.S_oeis_a085068.step x = y := by
  rw [OMA.S_oeis_a085068.step, Int.ceil_eq_iff.mpr ⟨h1, h2⟩, h3]

private theorem exists_0 : ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((6561 * 0 + 4535 : ℕ) : ℚ) = (m : ℚ) := by
  refine ⟨10, by norm_num, 80552, ?_⟩
  rw [show ((6561 * 0 + 4535 : ℕ) : ℚ) = (4535 : ℚ) by norm_num]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 4535) (y := (18140 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 6047) (y := (24188 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 8063) (y := (32252 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 10751) (y := (43004 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 14335) (y := (57340 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 19114) (y := (76456 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 25486) (y := (101944 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 33982) (y := (135928 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 45310) (y := (181240 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 60414) (y := (80552 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  norm_num
private theorem exists_1 : ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((6561 * 1 + 4535 : ℕ) : ℚ) = (m : ℚ) := by
  refine ⟨10, by norm_num, 197060, ?_⟩
  rw [show ((6561 * 1 + 4535 : ℕ) : ℚ) = (11096 : ℚ) by norm_num]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 11096) (y := (44384 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 14795) (y := (59180 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 19727) (y := (78908 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 26303) (y := (105212 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 35071) (y := (140284 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 46762) (y := (187048 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 62350) (y := (249400 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 83134) (y := (332536 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 110846) (y := (443384 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 147795) (y := (197060 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  norm_num
private theorem exists_2 : ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((6561 * 2 + 4535 : ℕ) : ℚ) = (m : ℚ) := by
  refine ⟨9, by norm_num, 235176, ?_⟩
  rw [show ((6561 * 2 + 4535 : ℕ) : ℚ) = (17657 : ℚ) by norm_num]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 17657) (y := (70628 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 23543) (y := (94172 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 31391) (y := (125564 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 41855) (y := (167420 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 55807) (y := (223228 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 74410) (y := (297640 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 99214) (y := (396856 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 132286) (y := (529144 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 176382) (y := (235176 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  norm_num
private theorem exists_3 : ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((6561 * 3 + 4535 : ℕ) : ℚ) = (m : ℚ) := by
  refine ⟨12, by norm_num, 764584, ?_⟩
  rw [show ((6561 * 3 + 4535 : ℕ) : ℚ) = (24218 : ℚ) by norm_num]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 24218) (y := (96872 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 32291) (y := (129164 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 43055) (y := (172220 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 57407) (y := (229628 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 76543) (y := (306172 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 102058) (y := (408232 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 136078) (y := (544312 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 181438) (y := (725752 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 241918) (y := (967672 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 322558) (y := (1290232 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 430078) (y := (1720312 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 573438) (y := (764584 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  norm_num
private theorem exists_4 : ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((6561 * 4 + 4535 : ℕ) : ℚ) = (m : ℚ) := by
  refine ⟨26, by norm_num, 54535544, ?_⟩
  rw [show ((6561 * 4 + 4535 : ℕ) : ℚ) = (30779 : ℚ) by norm_num]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 30779) (y := (123116 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 41039) (y := (164156 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 54719) (y := (218876 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 72959) (y := (291836 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 97279) (y := (389116 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 129706) (y := (518824 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 172942) (y := (691768 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 230590) (y := (922360 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 307454) (y := (1229816 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 409939) (y := (1639756 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 546586) (y := (2186344 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 728782) (y := (2915128 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 971710) (y := (3886840 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 1295614) (y := (5182456 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 1727486) (y := (6909944 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 2303315) (y := (9213260 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 3071087) (y := (12284348 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 4094783) (y := (16379132 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 5459711) (y := (21838844 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 7279615) (y := (29118460 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 9706154) (y := (38824616 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 12941539) (y := (51766156 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 17255386) (y := (69021544 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 23007182) (y := (92028728 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 30676243) (y := (122704972 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 40901658) (y := (54535544 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  norm_num
private theorem exists_5 : ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((6561 * 5 + 4535 : ℕ) : ℚ) = (m : ℚ) := by
  refine ⟨9, by norm_num, 497320, ?_⟩
  rw [show ((6561 * 5 + 4535 : ℕ) : ℚ) = (37340 : ℚ) by norm_num]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 37340) (y := (149360 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 49787) (y := (199148 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 66383) (y := (265532 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 88511) (y := (354044 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 118015) (y := (472060 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 157354) (y := (629416 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 209806) (y := (839224 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 279742) (y := (1118968 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 372990) (y := (497320 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  norm_num
private theorem exists_6 : ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((6561 * 6 + 4535 : ℕ) : ℚ) = (m : ℚ) := by
  refine ⟨16, by norm_num, 4380328, ?_⟩
  rw [show ((6561 * 6 + 4535 : ℕ) : ℚ) = (43901 : ℚ) by norm_num]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 43901) (y := (175604 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 58535) (y := (234140 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 78047) (y := (312188 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 104063) (y := (416252 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 138751) (y := (555004 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 185002) (y := (740008 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 246670) (y := (986680 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 328894) (y := (1315576 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 438526) (y := (1754104 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 584702) (y := (2338808 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 779603) (y := (3118412 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 1039471) (y := (4157884 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 1385962) (y := (5543848 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 1847950) (y := (7391800 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 2463934) (y := (9855736 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 3285246) (y := (4380328 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  norm_num
private theorem exists_7 : ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((6561 * 7 + 4535 : ℕ) : ℚ) = (m : ℚ) := by
  refine ⟨13, by norm_num, 2124116, ?_⟩
  rw [show ((6561 * 7 + 4535 : ℕ) : ℚ) = (50462 : ℚ) by norm_num]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 50462) (y := (201848 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 67283) (y := (269132 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 89711) (y := (358844 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 119615) (y := (478460 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 159487) (y := (637948 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 212650) (y := (850600 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 283534) (y := (1134136 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 378046) (y := (1512184 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 504062) (y := (2016248 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 672083) (y := (2688332 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 896111) (y := (3584444 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 1194815) (y := (4779260 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 1593087) (y := (2124116 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  norm_num
private theorem exists_8 : ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((6561 * 8 + 4535 : ℕ) : ℚ) = (m : ℚ) := by
  refine ⟨9, by norm_num, 759464, ?_⟩
  rw [show ((6561 * 8 + 4535 : ℕ) : ℚ) = (57023 : ℚ) by norm_num]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 57023) (y := (228092 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 76031) (y := (304124 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 101375) (y := (405500 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 135167) (y := (540668 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 180223) (y := (720892 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 240298) (y := (961192 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 320398) (y := (1281592 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 427198) (y := (1708792 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 569598) (y := (759464 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  norm_num
private theorem exists_9 : ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((6561 * 9 + 4535 : ℕ) : ℚ) = (m : ℚ) := by
  refine ⟨10, by norm_num, 1129128, ?_⟩
  rw [show ((6561 * 9 + 4535 : ℕ) : ℚ) = (63584 : ℚ) by norm_num]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 63584) (y := (254336 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 84779) (y := (339116 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 113039) (y := (452156 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 150719) (y := (602876 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 200959) (y := (803836 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 267946) (y := (1071784 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 357262) (y := (1429048 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 476350) (y := (1905400 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 635134) (y := (2540536 / 3 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  rw [Function.iterate_succ_apply, step_of_ceil (c := 846846) (y := (1129128 : ℚ)) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

def H1 : Prop := ∀ s : ℕ, s ≤ 9 → ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((6561 * s + 4535 : ℕ) : ℚ) = (m : ℚ)

def H2 : Prop := ∀ s : ℕ, 9 < s → ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, (OMA.S_oeis_a085068.step^[k]) ((6561 * s + 4535 : ℕ) : ℚ) = (m : ℚ)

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

theorem main : H1 → H2 → OMA.R_oeis_a085068_R1_H4_R1_H4_R1_H1_R1.H3 := by
  intro h1 h2 s
  rcases Nat.lt_or_ge 9 s with h | h
  · exact h2 s h
  · exact h1 s h

end OMA.R_oeis_a085068_R1_H4_R1_H4_R1_H1_R1_H3_R1
