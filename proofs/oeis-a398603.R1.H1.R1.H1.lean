import OMAReductions.R_oeis_a398603_R1_H1_R1
import Mathlib

-- Step oeis-a398603.R1.H1.R1.H1: the explicit progressions of sums of two positive squares for lengths 13 to 37.

open OMA.S_oeis_a398603

/-!
For each length n from 13 to 37 the progression ends at M and has difference D as in the statement. Every one of
its n terms M - D * i is written as a sum of two positive squares (found by search, checked here by `norm_num`).
-/

private theorem c13 : ∀ i < 13, P2 (2225 - 84 * i) := by
  intro i hi
  interval_cases i
  · refine ⟨4, 47, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 46, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 44, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 38, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 40, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 38, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 40, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨26, 31, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 32, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 38, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨4, 37, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨25, 26, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16, 31, ?_, ?_, ?_⟩ <;> norm_num

private theorem c14 : ∀ i < 14, P2 (2309 - 84 * i) := by
  intro i hi
  interval_cases i
  · refine ⟨10, 47, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨4, 47, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 46, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 44, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 38, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 40, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 38, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 40, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨26, 31, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 32, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 38, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨4, 37, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨25, 26, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16, 31, ?_, ?_, ?_⟩ <;> norm_num

private theorem c15 : ∀ i < 15, P2 (2393 - 84 * i) := by
  intro i hi
  interval_cases i
  · refine ⟨32, 37, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10, 47, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨4, 47, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 46, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 44, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 38, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 40, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 38, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 40, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨26, 31, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 32, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 38, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨4, 37, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨25, 26, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16, 31, ?_, ?_, ?_⟩ <;> norm_num

private theorem c16 : ∀ i < 16, P2 (2477 - 84 * i) := by
  intro i hi
  interval_cases i
  · refine ⟨19, 46, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨32, 37, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10, 47, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨4, 47, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 46, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 44, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 38, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 40, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 38, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 40, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨26, 31, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 32, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 38, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨4, 37, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨25, 26, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16, 31, ?_, ?_, ?_⟩ <;> norm_num

private theorem c17 : ∀ i < 17, P2 (2561 - 84 * i) := by
  intro i hi
  interval_cases i
  · refine ⟨25, 44, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 46, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨32, 37, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10, 47, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨4, 47, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 46, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 44, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 38, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 40, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 38, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 40, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨26, 31, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 32, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 38, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨4, 37, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨25, 26, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16, 31, ?_, ?_, ?_⟩ <;> norm_num

private theorem c18 : ∀ i < 18, P2 (2645 - 84 * i) := by
  intro i hi
  interval_cases i
  · refine ⟨23, 46, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨25, 44, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 46, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨32, 37, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10, 47, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨4, 47, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 46, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 44, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 38, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 40, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 38, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 40, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨26, 31, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 32, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 38, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨4, 37, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨25, 26, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16, 31, ?_, ?_, ?_⟩ <;> norm_num

private theorem c19 : ∀ i < 19, P2 (2729 - 84 * i) := by
  intro i hi
  interval_cases i
  · refine ⟨5, 52, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 46, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨25, 44, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 46, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨32, 37, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10, 47, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨4, 47, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 46, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 44, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 38, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 40, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 38, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 40, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨26, 31, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 32, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 38, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨4, 37, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨25, 26, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16, 31, ?_, ?_, ?_⟩ <;> norm_num

private theorem c20 : ∀ i < 20, P2 (2813 - 84 * i) := by
  intro i hi
  interval_cases i
  · refine ⟨2, 53, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 52, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 46, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨25, 44, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 46, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨32, 37, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10, 47, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨4, 47, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 46, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 44, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 38, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 40, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 38, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 40, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨26, 31, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 32, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 38, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨4, 37, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨25, 26, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16, 31, ?_, ?_, ?_⟩ <;> norm_num

private theorem c21 : ∀ i < 21, P2 (2897 - 84 * i) := by
  intro i hi
  interval_cases i
  · refine ⟨31, 44, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨2, 53, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 52, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 46, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨25, 44, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 46, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨32, 37, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10, 47, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨4, 47, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 46, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 44, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 38, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17, 40, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19, 38, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11, 40, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨26, 31, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 32, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5, 38, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨4, 37, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨25, 26, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨16, 31, ?_, ?_, ?_⟩ <;> norm_num

private theorem c22 : ∀ i < 22, P2 (71633 - 2772 * i) := by
  intro i hi
  interval_cases i
  · refine ⟨148, 223, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨94, 245, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨133, 220, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨154, 199, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨104, 223, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨157, 182, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨155, 176, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨50, 223, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨76, 209, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨74, 203, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨52, 203, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨71, 190, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨55, 188, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨109, 154, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨8, 181, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨98, 143, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨41, 160, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨22, 155, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨91, 116, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14, 137, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨8, 127, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14, 115, ?_, ?_, ?_⟩ <;> norm_num

private theorem c23 : ∀ i < 23, P2 (479581 - 21252 * i) := by
  intro i hi
  interval_cases i
  · refine ⟨59, 690, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨52, 675, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨126, 649, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨33, 644, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨38, 627, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨235, 564, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨63, 590, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨84, 569, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨107, 546, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨312, 437, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨105, 506, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨28, 495, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨291, 374, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨51, 448, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨63, 422, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨40, 399, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨110, 357, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨224, 261, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18, 311, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨63, 268, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨150, 179, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨117, 140, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨74, 81, ?_, ?_, ?_⟩ <;> norm_num

private theorem c24 : ∀ i < 24, P2 (664445 - 21252 * i) := by
  intro i hi
  interval_cases i
  · refine ⟨43, 814, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨467, 652, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨146, 775, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨8, 775, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨454, 611, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨316, 677, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨223, 698, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨55, 716, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨85, 698, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨316, 611, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨55, 670, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨247, 608, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨190, 611, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨355, 512, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨401, 454, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨76, 583, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨187, 538, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨85, 544, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨170, 503, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨121, 496, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨146, 467, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨8, 467, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨190, 401, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨100, 407, ?_, ?_, ?_⟩ <;> norm_num

private theorem c25 : ∀ i < 25, P2 (685697 - 21252 * i) := by
  intro i hi
  interval_cases i
  · refine ⟨289, 776, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨43, 814, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨467, 652, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨146, 775, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨8, 775, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨454, 611, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨316, 677, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨223, 698, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨55, 716, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨85, 698, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨316, 611, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨55, 670, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨247, 608, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨190, 611, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨355, 512, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨401, 454, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨76, 583, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨187, 538, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨85, 544, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨170, 503, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨121, 496, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨146, 467, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨8, 467, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨190, 401, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨100, 407, ?_, ?_, ?_⟩ <;> norm_num

private theorem c26 : ∀ i < 26, P2 (1141625 - 42504 * i) := by
  intro i hi
  interval_cases i
  · refine ⟨56, 1067, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨140, 1039, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨704, 749, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨8, 1007, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨547, 820, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨151, 952, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨176, 925, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨71, 916, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨77, 892, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨308, 815, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨133, 836, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨41, 820, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨539, 584, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨28, 767, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨188, 715, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨217, 676, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨280, 619, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨199, 616, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨28, 613, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨143, 560, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨32, 539, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨55, 496, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨56, 451, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨148, 377, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨77, 340, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨8, 281, ?_, ?_, ?_⟩ <;> norm_num

private theorem c27 : ∀ i < 27, P2 (1184129 - 42504 * i) := by
  intro i hi
  interval_cases i
  · refine ⟨473, 980, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨56, 1067, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨140, 1039, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨704, 749, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨8, 1007, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨547, 820, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨151, 952, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨176, 925, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨71, 916, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨77, 892, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨308, 815, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨133, 836, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨41, 820, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨539, 584, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨28, 767, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨188, 715, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨217, 676, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨280, 619, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨199, 616, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨28, 613, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨143, 560, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨32, 539, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨55, 496, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨56, 451, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨148, 377, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨77, 340, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨8, 281, ?_, ?_, ?_⟩ <;> norm_num

private theorem c28 : ∀ i < 28, P2 (4281133 - 63756 * i) := by
  intro i hi
  interval_cases i
  · refine ⟨738, 1933, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨304, 2031, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨711, 1910, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨349, 1992, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨78, 2005, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨232, 1977, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1086, 1649, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨965, 1704, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨186, 1933, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1145, 1548, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨722, 1767, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨531, 1816, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨619, 1770, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨87, 1856, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨718, 1695, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨272, 1803, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨246, 1789, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨216, 1775, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨25, 1770, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨925, 1488, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨507, 1658, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1044, 1361, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨74, 1695, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨389, 1632, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨45, 1658, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨668, 1497, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨186, 1609, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1011, 1240, ?_, ?_, ?_⟩ <;> norm_num

private theorem c29 : ∀ i < 29, P2 (4344889 - 63756 * i) := by
  intro i hi
  interval_cases i
  · refine ⟨780, 1933, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨738, 1933, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨304, 2031, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨711, 1910, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨349, 1992, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨78, 2005, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨232, 1977, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1086, 1649, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨965, 1704, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨186, 1933, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1145, 1548, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨722, 1767, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨531, 1816, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨619, 1770, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨87, 1856, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨718, 1695, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨272, 1803, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨246, 1789, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨216, 1775, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨25, 1770, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨925, 1488, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨507, 1658, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1044, 1361, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨74, 1695, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨389, 1632, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨45, 1658, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨668, 1497, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨186, 1609, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1011, 1240, ?_, ?_, ?_⟩ <;> norm_num

private theorem c30 : ∀ i < 30, P2 (4408645 - 63756 * i) := by
  intro i hi
  interval_cases i
  · refine ⟨106, 2097, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨780, 1933, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨738, 1933, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨304, 2031, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨711, 1910, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨349, 1992, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨78, 2005, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨232, 1977, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1086, 1649, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨965, 1704, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨186, 1933, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1145, 1548, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨722, 1767, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨531, 1816, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨619, 1770, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨87, 1856, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨718, 1695, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨272, 1803, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨246, 1789, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨216, 1775, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨25, 1770, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨925, 1488, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨507, 1658, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1044, 1361, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨74, 1695, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨389, 1632, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨45, 1658, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨668, 1497, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨186, 1609, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1011, 1240, ?_, ?_, ?_⟩ <;> norm_num

private theorem c31 : ∀ i < 31, P2 (25371361 - 772464 * i) := by
  intro i hi
  interval_cases i
  · refine ⟨1860, 4681, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨3444, 3569, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨2448, 4223, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨2305, 4212, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨112, 4719, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨2304, 4025, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨2169, 4004, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨33, 4468, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨335, 4368, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨496, 4263, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨364, 4185, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1001, 3984, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨2532, 3113, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨2760, 2777, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨852, 3719, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1545, 3376, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1876, 3081, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1127, 3312, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1945, 2772, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨924, 3137, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1080, 2959, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨71, 3024, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1913, 2172, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1640, 2217, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨649, 2532, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨985, 2256, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨831, 2144, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨233, 2112, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨945, 1688, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨264, 1703, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨100, 1479, ?_, ?_, ?_⟩ <;> norm_num

private theorem c32 : ∀ i < 32, P2 (26143825 - 772464 * i) := by
  intro i hi
  interval_cases i
  · refine ⟨516, 5087, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1860, 4681, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨3444, 3569, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨2448, 4223, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨2305, 4212, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨112, 4719, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨2304, 4025, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨2169, 4004, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨33, 4468, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨335, 4368, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨496, 4263, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨364, 4185, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1001, 3984, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨2532, 3113, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨2760, 2777, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨852, 3719, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1545, 3376, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1876, 3081, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1127, 3312, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1945, 2772, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨924, 3137, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1080, 2959, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨71, 3024, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1913, 2172, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1640, 2217, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨649, 2532, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨985, 2256, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨831, 2144, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨233, 2112, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨945, 1688, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨264, 1703, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨100, 1479, ?_, ?_, ?_⟩ <;> norm_num

private theorem c33 : ∀ i < 33, P2 (33344305 - 825132 * i) := by
  intro i hi
  interval_cases i
  · refine ⟨1692, 5521, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1087, 5598, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨2595, 4996, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1395, 5378, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨156, 5479, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1198, 5271, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨77, 5328, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨2059, 4830, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨343, 5160, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1274, 4929, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨2091, 4552, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1027, 4818, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨2345, 4236, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨758, 4695, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨604, 4629, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨581, 4542, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7, 4488, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨2015, 3906, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨923, 4200, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨691, 4146, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨84, 4103, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨23, 4002, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨2576, 2925, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨2485, 2862, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1076, 3519, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1233, 3346, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1252, 3213, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1750, 2829, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1353, 2900, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨946, 2919, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨131, 2928, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨362, 2763, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1041, 2420, ?_, ?_, ?_⟩ <;> norm_num

private theorem c34 : ∀ i < 34, P2 (852688273 - 12517428 * i) := by
  intro i hi
  interval_cases i
  · refine ⟨16383, 24172, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨522, 28981, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10419, 26816, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨183, 28550, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨6969, 27460, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5517, 27562, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨2019, 27812, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨774, 27649, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨185, 27432, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12645, 24086, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨3907, 26688, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨9607, 24954, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨9201, 24856, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12678, 23005, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨8716, 24525, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11423, 23118, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1380, 25505, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12261, 22126, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨6320, 24237, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15625, 19254, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨8807, 22908, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1546, 24237, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨2691, 23876, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨6070, 22977, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨9799, 21360, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨3258, 23003, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨3604, 22677, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨3126, 22471, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨2295, 22292, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨4365, 21694, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨4988, 21267, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨6318, 20609, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨3756, 20929, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨843, 20950, ?_, ?_, ?_⟩ <;> norm_num

private theorem c35 : ∀ i < 35, P2 (1138267241 - 25034856 * i) := by
  intro i hi
  interval_cases i
  · refine ⟨16621, 29360, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨2368, 33281, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨9923, 31460, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14872, 29017, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨8564, 31061, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10231, 30140, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨2816, 31307, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨6793, 30280, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15053, 26672, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17204, 24839, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨2084, 29725, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨935, 29360, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17020, 23413, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨4972, 28073, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨6451, 27316, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5924, 26975, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨6317, 26416, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14017, 22720, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5668, 25603, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1991, 25664, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨11261, 22600, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1361, 24712, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10180, 21997, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5143, 23152, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨2419, 23056, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1279, 22600, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨4037, 21704, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13648, 16615, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨1867, 20828, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨8041, 18644, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨2860, 19469, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨88, 19031, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨8440, 16307, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨368, 17663, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7024, 15419, ?_, ?_, ?_⟩ <;> norm_num

private theorem c36 : ∀ i < 36, P2 (3106000349 - 25438644 * i) := by
  intro i hi
  interval_cases i
  · refine ⟨26885, 48818, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨448, 55501, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨3031, 55190, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19009, 51656, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨38147, 39358, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨37648, 39515, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨2159, 54302, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨8396, 53455, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨21746, 49291, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨22627, 48632, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨25322, 47015, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17812, 50089, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7315, 52414, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨24244, 46771, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7087, 51958, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨9980, 51233, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨6821, 51502, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15124, 49445, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15566, 49049, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨2023, 51172, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10, 50963, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨8960, 49915, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨8390, 49759, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18631, 46624, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19093, 46162, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨800, 49693, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5863, 49094, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12215, 47644, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14179, 46826, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5717, 48328, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨3185, 48298, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨3713, 47996, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨20779, 43130, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13744, 45581, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨30217, 36442, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨29972, 36295, ?_, ?_, ?_⟩ <;> norm_num

private theorem c37 : ∀ i < 37, P2 (3131438993 - 25438644 * i) := by
  intro i hi
  interval_cases i
  · refine ⟨7807, 55412, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨26885, 48818, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨448, 55501, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨3031, 55190, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19009, 51656, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨38147, 39358, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨37648, 39515, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨2159, 54302, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨8396, 53455, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨21746, 49291, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨22627, 48632, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨25322, 47015, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨17812, 50089, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7315, 52414, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨24244, 46771, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨7087, 51958, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨9980, 51233, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨6821, 51502, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15124, 49445, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨15566, 49049, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨2023, 51172, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨10, 50963, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨8960, 49915, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨8390, 49759, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨18631, 46624, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨19093, 46162, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨800, 49693, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5863, 49094, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨12215, 47644, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨14179, 46826, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨5717, 48328, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨3185, 48298, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨3713, 47996, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨20779, 43130, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨13744, 45581, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨30217, 36442, ?_, ?_, ?_⟩ <;> norm_num
  · refine ⟨29972, 36295, ?_, ?_, ?_⟩ <;> norm_num

theorem OMA.solution : OMA.R_oeis_a398603_R1_H1_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact ⟨2225, 84, rfl, rfl, by norm_num, by norm_num, c13⟩
  · exact ⟨2309, 84, rfl, rfl, by norm_num, by norm_num, c14⟩
  · exact ⟨2393, 84, rfl, rfl, by norm_num, by norm_num, c15⟩
  · exact ⟨2477, 84, rfl, rfl, by norm_num, by norm_num, c16⟩
  · exact ⟨2561, 84, rfl, rfl, by norm_num, by norm_num, c17⟩
  · exact ⟨2645, 84, rfl, rfl, by norm_num, by norm_num, c18⟩
  · exact ⟨2729, 84, rfl, rfl, by norm_num, by norm_num, c19⟩
  · exact ⟨2813, 84, rfl, rfl, by norm_num, by norm_num, c20⟩
  · exact ⟨2897, 84, rfl, rfl, by norm_num, by norm_num, c21⟩
  · exact ⟨71633, 2772, rfl, rfl, by norm_num, by norm_num, c22⟩
  · exact ⟨479581, 21252, rfl, rfl, by norm_num, by norm_num, c23⟩
  · exact ⟨664445, 21252, rfl, rfl, by norm_num, by norm_num, c24⟩
  · exact ⟨685697, 21252, rfl, rfl, by norm_num, by norm_num, c25⟩
  · exact ⟨1141625, 42504, rfl, rfl, by norm_num, by norm_num, c26⟩
  · exact ⟨1184129, 42504, rfl, rfl, by norm_num, by norm_num, c27⟩
  · exact ⟨4281133, 63756, rfl, rfl, by norm_num, by norm_num, c28⟩
  · exact ⟨4344889, 63756, rfl, rfl, by norm_num, by norm_num, c29⟩
  · exact ⟨4408645, 63756, rfl, rfl, by norm_num, by norm_num, c30⟩
  · exact ⟨25371361, 772464, rfl, rfl, by norm_num, by norm_num, c31⟩
  · exact ⟨26143825, 772464, rfl, rfl, by norm_num, by norm_num, c32⟩
  · exact ⟨33344305, 825132, rfl, rfl, by norm_num, by norm_num, c33⟩
  · exact ⟨852688273, 12517428, rfl, rfl, by norm_num, by norm_num, c34⟩
  · exact ⟨1138267241, 25034856, rfl, rfl, by norm_num, by norm_num, c35⟩
  · exact ⟨3106000349, 25438644, rfl, rfl, by norm_num, by norm_num, c36⟩
  · exact ⟨3131438993, 25438644, rfl, rfl, by norm_num, by norm_num, c37⟩
