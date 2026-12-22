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
  · exact ⟨4, 47, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 46, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 44, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 38, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 40, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 38, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 40, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨26, 31, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 32, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 38, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 37, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨25, 26, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨16, 31, by norm_num, by norm_num, by norm_num⟩

private theorem c14 : ∀ i < 14, P2 (2309 - 84 * i) := by
  intro i hi
  interval_cases i
  · exact ⟨10, 47, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 47, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 46, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 44, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 38, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 40, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 38, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 40, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨26, 31, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 32, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 38, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 37, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨25, 26, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨16, 31, by norm_num, by norm_num, by norm_num⟩

private theorem c15 : ∀ i < 15, P2 (2393 - 84 * i) := by
  intro i hi
  interval_cases i
  · exact ⟨32, 37, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 47, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 47, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 46, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 44, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 38, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 40, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 38, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 40, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨26, 31, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 32, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 38, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 37, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨25, 26, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨16, 31, by norm_num, by norm_num, by norm_num⟩

private theorem c16 : ∀ i < 16, P2 (2477 - 84 * i) := by
  intro i hi
  interval_cases i
  · exact ⟨19, 46, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 37, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 47, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 47, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 46, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 44, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 38, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 40, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 38, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 40, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨26, 31, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 32, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 38, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 37, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨25, 26, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨16, 31, by norm_num, by norm_num, by norm_num⟩

private theorem c17 : ∀ i < 17, P2 (2561 - 84 * i) := by
  intro i hi
  interval_cases i
  · exact ⟨25, 44, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 46, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 37, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 47, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 47, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 46, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 44, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 38, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 40, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 38, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 40, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨26, 31, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 32, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 38, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 37, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨25, 26, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨16, 31, by norm_num, by norm_num, by norm_num⟩

private theorem c18 : ∀ i < 18, P2 (2645 - 84 * i) := by
  intro i hi
  interval_cases i
  · exact ⟨23, 46, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨25, 44, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 46, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 37, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 47, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 47, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 46, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 44, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 38, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 40, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 38, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 40, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨26, 31, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 32, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 38, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 37, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨25, 26, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨16, 31, by norm_num, by norm_num, by norm_num⟩

private theorem c19 : ∀ i < 19, P2 (2729 - 84 * i) := by
  intro i hi
  interval_cases i
  · exact ⟨5, 52, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 46, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨25, 44, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 46, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 37, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 47, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 47, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 46, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 44, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 38, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 40, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 38, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 40, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨26, 31, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 32, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 38, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 37, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨25, 26, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨16, 31, by norm_num, by norm_num, by norm_num⟩

private theorem c20 : ∀ i < 20, P2 (2813 - 84 * i) := by
  intro i hi
  interval_cases i
  · exact ⟨2, 53, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 52, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 46, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨25, 44, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 46, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 37, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 47, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 47, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 46, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 44, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 38, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 40, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 38, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 40, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨26, 31, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 32, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 38, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 37, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨25, 26, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨16, 31, by norm_num, by norm_num, by norm_num⟩

private theorem c21 : ∀ i < 21, P2 (2897 - 84 * i) := by
  intro i hi
  interval_cases i
  · exact ⟨31, 44, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 53, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 52, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 46, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨25, 44, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 46, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 37, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 47, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 47, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 46, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 44, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 38, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 40, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 38, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 40, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨26, 31, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 32, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 38, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 37, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨25, 26, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨16, 31, by norm_num, by norm_num, by norm_num⟩

private theorem c22 : ∀ i < 22, P2 (71633 - 2772 * i) := by
  intro i hi
  interval_cases i
  · exact ⟨148, 223, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨94, 245, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨133, 220, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨154, 199, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨104, 223, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨157, 182, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨155, 176, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨50, 223, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨76, 209, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨74, 203, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨52, 203, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 190, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨55, 188, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, 154, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 181, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨98, 143, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 160, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 155, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨91, 116, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 137, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 127, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 115, by norm_num, by norm_num, by norm_num⟩

private theorem c23 : ∀ i < 23, P2 (479581 - 21252 * i) := by
  intro i hi
  interval_cases i
  · exact ⟨59, 690, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨52, 675, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨126, 649, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨33, 644, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨38, 627, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨235, 564, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨63, 590, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨84, 569, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨107, 546, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨312, 437, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨105, 506, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨28, 495, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨291, 374, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨51, 448, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨63, 422, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40, 399, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨110, 357, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨224, 261, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, 311, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨63, 268, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨150, 179, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨117, 140, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨74, 81, by norm_num, by norm_num, by norm_num⟩

private theorem c24 : ∀ i < 24, P2 (664445 - 21252 * i) := by
  intro i hi
  interval_cases i
  · exact ⟨43, 814, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨467, 652, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨146, 775, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 775, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨454, 611, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨316, 677, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨223, 698, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨55, 716, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨85, 698, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨316, 611, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨55, 670, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨247, 608, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨190, 611, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨355, 512, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨401, 454, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨76, 583, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨187, 538, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨85, 544, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨170, 503, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨121, 496, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨146, 467, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 467, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨190, 401, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨100, 407, by norm_num, by norm_num, by norm_num⟩

private theorem c25 : ∀ i < 25, P2 (685697 - 21252 * i) := by
  intro i hi
  interval_cases i
  · exact ⟨289, 776, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 814, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨467, 652, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨146, 775, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 775, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨454, 611, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨316, 677, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨223, 698, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨55, 716, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨85, 698, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨316, 611, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨55, 670, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨247, 608, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨190, 611, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨355, 512, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨401, 454, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨76, 583, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨187, 538, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨85, 544, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨170, 503, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨121, 496, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨146, 467, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 467, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨190, 401, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨100, 407, by norm_num, by norm_num, by norm_num⟩

private theorem c26 : ∀ i < 26, P2 (1141625 - 42504 * i) := by
  intro i hi
  interval_cases i
  · exact ⟨56, 1067, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨140, 1039, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨704, 749, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 1007, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨547, 820, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨151, 952, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨176, 925, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 916, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨77, 892, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨308, 815, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨133, 836, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 820, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨539, 584, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨28, 767, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨188, 715, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨217, 676, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨280, 619, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨199, 616, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨28, 613, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨143, 560, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 539, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨55, 496, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨56, 451, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨148, 377, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨77, 340, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 281, by norm_num, by norm_num, by norm_num⟩

private theorem c27 : ∀ i < 27, P2 (1184129 - 42504 * i) := by
  intro i hi
  interval_cases i
  · exact ⟨473, 980, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨56, 1067, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨140, 1039, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨704, 749, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 1007, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨547, 820, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨151, 952, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨176, 925, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 916, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨77, 892, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨308, 815, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨133, 836, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 820, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨539, 584, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨28, 767, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨188, 715, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨217, 676, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨280, 619, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨199, 616, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨28, 613, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨143, 560, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 539, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨55, 496, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨56, 451, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨148, 377, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨77, 340, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 281, by norm_num, by norm_num, by norm_num⟩

private theorem c28 : ∀ i < 28, P2 (4281133 - 63756 * i) := by
  intro i hi
  interval_cases i
  · exact ⟨738, 1933, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨304, 2031, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨711, 1910, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨349, 1992, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨78, 2005, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨232, 1977, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1086, 1649, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨965, 1704, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨186, 1933, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1145, 1548, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨722, 1767, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨531, 1816, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨619, 1770, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨87, 1856, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨718, 1695, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨272, 1803, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨246, 1789, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨216, 1775, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨25, 1770, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨925, 1488, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨507, 1658, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1044, 1361, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨74, 1695, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨389, 1632, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨45, 1658, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨668, 1497, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨186, 1609, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1011, 1240, by norm_num, by norm_num, by norm_num⟩

private theorem c29 : ∀ i < 29, P2 (4344889 - 63756 * i) := by
  intro i hi
  interval_cases i
  · exact ⟨780, 1933, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨738, 1933, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨304, 2031, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨711, 1910, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨349, 1992, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨78, 2005, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨232, 1977, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1086, 1649, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨965, 1704, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨186, 1933, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1145, 1548, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨722, 1767, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨531, 1816, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨619, 1770, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨87, 1856, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨718, 1695, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨272, 1803, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨246, 1789, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨216, 1775, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨25, 1770, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨925, 1488, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨507, 1658, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1044, 1361, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨74, 1695, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨389, 1632, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨45, 1658, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨668, 1497, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨186, 1609, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1011, 1240, by norm_num, by norm_num, by norm_num⟩

private theorem c30 : ∀ i < 30, P2 (4408645 - 63756 * i) := by
  intro i hi
  interval_cases i
  · exact ⟨106, 2097, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨780, 1933, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨738, 1933, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨304, 2031, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨711, 1910, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨349, 1992, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨78, 2005, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨232, 1977, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1086, 1649, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨965, 1704, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨186, 1933, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1145, 1548, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨722, 1767, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨531, 1816, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨619, 1770, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨87, 1856, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨718, 1695, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨272, 1803, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨246, 1789, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨216, 1775, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨25, 1770, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨925, 1488, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨507, 1658, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1044, 1361, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨74, 1695, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨389, 1632, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨45, 1658, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨668, 1497, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨186, 1609, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1011, 1240, by norm_num, by norm_num, by norm_num⟩

private theorem c31 : ∀ i < 31, P2 (25371361 - 772464 * i) := by
  intro i hi
  interval_cases i
  · exact ⟨1860, 4681, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3444, 3569, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2448, 4223, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2305, 4212, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨112, 4719, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2304, 4025, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2169, 4004, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨33, 4468, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨335, 4368, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨496, 4263, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨364, 4185, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1001, 3984, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2532, 3113, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2760, 2777, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨852, 3719, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1545, 3376, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1876, 3081, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1127, 3312, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1945, 2772, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨924, 3137, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1080, 2959, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 3024, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1913, 2172, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1640, 2217, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨649, 2532, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨985, 2256, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨831, 2144, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨233, 2112, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨945, 1688, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨264, 1703, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨100, 1479, by norm_num, by norm_num, by norm_num⟩

private theorem c32 : ∀ i < 32, P2 (26143825 - 772464 * i) := by
  intro i hi
  interval_cases i
  · exact ⟨516, 5087, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1860, 4681, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3444, 3569, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2448, 4223, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2305, 4212, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨112, 4719, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2304, 4025, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2169, 4004, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨33, 4468, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨335, 4368, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨496, 4263, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨364, 4185, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1001, 3984, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2532, 3113, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2760, 2777, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨852, 3719, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1545, 3376, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1876, 3081, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1127, 3312, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1945, 2772, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨924, 3137, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1080, 2959, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 3024, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1913, 2172, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1640, 2217, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨649, 2532, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨985, 2256, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨831, 2144, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨233, 2112, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨945, 1688, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨264, 1703, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨100, 1479, by norm_num, by norm_num, by norm_num⟩

private theorem c33 : ∀ i < 33, P2 (33344305 - 825132 * i) := by
  intro i hi
  interval_cases i
  · exact ⟨1692, 5521, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1087, 5598, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2595, 4996, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1395, 5378, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨156, 5479, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1198, 5271, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨77, 5328, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2059, 4830, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨343, 5160, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1274, 4929, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2091, 4552, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1027, 4818, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2345, 4236, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨758, 4695, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨604, 4629, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨581, 4542, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 4488, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2015, 3906, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨923, 4200, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨691, 4146, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨84, 4103, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 4002, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2576, 2925, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2485, 2862, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1076, 3519, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1233, 3346, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1252, 3213, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1750, 2829, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1353, 2900, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨946, 2919, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨131, 2928, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨362, 2763, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1041, 2420, by norm_num, by norm_num, by norm_num⟩

private theorem c34 : ∀ i < 34, P2 (852688273 - 12517428 * i) := by
  intro i hi
  interval_cases i
  · exact ⟨16383, 24172, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨522, 28981, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10419, 26816, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨183, 28550, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6969, 27460, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5517, 27562, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2019, 27812, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨774, 27649, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨185, 27432, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12645, 24086, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3907, 26688, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9607, 24954, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9201, 24856, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12678, 23005, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8716, 24525, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11423, 23118, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1380, 25505, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12261, 22126, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6320, 24237, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15625, 19254, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8807, 22908, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1546, 24237, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2691, 23876, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6070, 22977, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9799, 21360, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3258, 23003, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3604, 22677, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3126, 22471, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2295, 22292, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4365, 21694, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4988, 21267, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6318, 20609, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3756, 20929, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨843, 20950, by norm_num, by norm_num, by norm_num⟩

private theorem c35 : ∀ i < 35, P2 (1138267241 - 25034856 * i) := by
  intro i hi
  interval_cases i
  · exact ⟨16621, 29360, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2368, 33281, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9923, 31460, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14872, 29017, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8564, 31061, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10231, 30140, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2816, 31307, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6793, 30280, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15053, 26672, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17204, 24839, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2084, 29725, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨935, 29360, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17020, 23413, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4972, 28073, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6451, 27316, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5924, 26975, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6317, 26416, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14017, 22720, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5668, 25603, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1991, 25664, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11261, 22600, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1361, 24712, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10180, 21997, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5143, 23152, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2419, 23056, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1279, 22600, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4037, 21704, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13648, 16615, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1867, 20828, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8041, 18644, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2860, 19469, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨88, 19031, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8440, 16307, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨368, 17663, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7024, 15419, by norm_num, by norm_num, by norm_num⟩

private theorem c36 : ∀ i < 36, P2 (3106000349 - 25438644 * i) := by
  intro i hi
  interval_cases i
  · exact ⟨26885, 48818, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨448, 55501, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3031, 55190, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19009, 51656, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨38147, 39358, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37648, 39515, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2159, 54302, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8396, 53455, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21746, 49291, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22627, 48632, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨25322, 47015, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17812, 50089, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7315, 52414, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨24244, 46771, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7087, 51958, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9980, 51233, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6821, 51502, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15124, 49445, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15566, 49049, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2023, 51172, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 50963, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8960, 49915, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8390, 49759, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18631, 46624, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19093, 46162, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨800, 49693, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5863, 49094, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12215, 47644, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14179, 46826, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5717, 48328, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3185, 48298, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3713, 47996, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20779, 43130, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13744, 45581, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30217, 36442, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29972, 36295, by norm_num, by norm_num, by norm_num⟩

private theorem c37 : ∀ i < 37, P2 (3131438993 - 25438644 * i) := by
  intro i hi
  interval_cases i
  · exact ⟨7807, 55412, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨26885, 48818, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨448, 55501, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3031, 55190, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19009, 51656, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨38147, 39358, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37648, 39515, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2159, 54302, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8396, 53455, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21746, 49291, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22627, 48632, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨25322, 47015, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17812, 50089, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7315, 52414, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨24244, 46771, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7087, 51958, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9980, 51233, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6821, 51502, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15124, 49445, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15566, 49049, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2023, 51172, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 50963, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8960, 49915, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8390, 49759, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18631, 46624, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19093, 46162, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨800, 49693, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5863, 49094, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12215, 47644, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14179, 46826, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5717, 48328, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3185, 48298, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3713, 47996, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20779, 43130, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13744, 45581, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30217, 36442, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29972, 36295, by norm_num, by norm_num, by norm_num⟩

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
