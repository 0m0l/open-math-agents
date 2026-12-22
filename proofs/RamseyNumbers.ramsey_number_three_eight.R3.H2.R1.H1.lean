import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H2_R1
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

/-! The reduction extends the independent-set support representation in R3.
In the uniform case every support is one of the 21 pairs on seven labels. A
weighted triple count forces the support map to be bijective. The CSP below
records missing edges on disjoint supports and checks a branching proof by
Lean's kernel. The tables are generated from the lexicographic pairs,
four-subsets and perfect matchings, and independently checked in Lean. -/


/-! The 4-set arguments use the three complementary pairings of a 4-set. For the
6-set arguments we list the perfect matchings, and check that every complementary
pairing extends to a perfect matching in exactly three ways. -/

namespace OMA.Ramsey38.Uniform

open SimpleGraph Finset
open scoped BigOperators

def supports : Fin 21 → Finset (Fin 7) :=
  ![{0, 1}, {0, 2}, {0, 3}, {0, 4}, {0, 5}, {0, 6}, {1, 2}, {1, 3}, {1, 4}, {1, 5}, {1, 6}, {2, 3}, {2, 4}, {2, 5}, {2, 6}, {3, 4}, {3, 5}, {3, 6}, {4, 5}, {4, 6}, {5, 6}]

def fourSets : Fin 35 → Finset (Fin 7) :=
  ![{0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 2, 5}, {0, 1, 2, 6}, {0, 1, 3, 4}, {0, 1, 3, 5}, {0, 1, 3, 6}, {0, 1, 4, 5}, {0, 1, 4, 6}, {0, 1, 5, 6}, {0, 2, 3, 4}, {0, 2, 3, 5}, {0, 2, 3, 6}, {0, 2, 4, 5}, {0, 2, 4, 6}, {0, 2, 5, 6}, {0, 3, 4, 5}, {0, 3, 4, 6}, {0, 3, 5, 6}, {0, 4, 5, 6}, {1, 2, 3, 4}, {1, 2, 3, 5}, {1, 2, 3, 6}, {1, 2, 4, 5}, {1, 2, 4, 6}, {1, 2, 5, 6}, {1, 3, 4, 5}, {1, 3, 4, 6}, {1, 3, 5, 6}, {1, 4, 5, 6}, {2, 3, 4, 5}, {2, 3, 4, 6}, {2, 3, 5, 6}, {2, 4, 5, 6}, {3, 4, 5, 6}]

def pairs : Fin 105 → Fin 21 × Fin 21 :=
  ![(0, 11), (1, 7), (2, 6), (0, 12), (1, 8), (3, 6), (0, 13), (1, 9), (4, 6), (0, 14), (1, 10), (5, 6), (0, 15), (2, 8), (3, 7), (0, 16), (2, 9), (4, 7), (0, 17), (2, 10), (5, 7), (0, 18), (3, 9), (4, 8), (0, 19), (3, 10), (5, 8), (0, 20), (4, 10), (5, 9), (1, 15), (2, 12), (3, 11), (1, 16), (2, 13), (4, 11), (1, 17), (2, 14), (5, 11), (1, 18), (3, 13), (4, 12), (1, 19), (3, 14), (5, 12), (1, 20), (4, 14), (5, 13), (2, 18), (3, 16), (4, 15), (2, 19), (3, 17), (5, 15), (2, 20), (4, 17), (5, 16), (3, 20), (4, 19), (5, 18), (6, 15), (7, 12), (8, 11), (6, 16), (7, 13), (9, 11), (6, 17), (7, 14), (10, 11), (6, 18), (8, 13), (9, 12), (6, 19), (8, 14), (10, 12), (6, 20), (9, 14), (10, 13), (7, 18), (8, 16), (9, 15), (7, 19), (8, 17), (10, 15), (7, 20), (9, 17), (10, 16), (8, 20), (9, 19), (10, 18), (11, 18), (12, 16), (13, 15), (11, 19), (12, 17), (14, 15), (11, 20), (13, 17), (14, 16), (12, 20), (13, 19), (14, 18), (15, 20), (16, 19), (17, 18)]

def rows : Fin 140 → Fin 3 → Fin 105 :=
  ![![0, 1, 2], ![3, 4, 5], ![6, 7, 8], ![9, 10, 11], ![12, 13, 14], ![15, 16, 17], ![18, 19, 20], ![21, 22, 23], ![24, 25, 26], ![27, 28, 29], ![30, 31, 32], ![33, 34, 35], ![36, 37, 38], ![39, 40, 41], ![42, 43, 44], ![45, 46, 47], ![48, 49, 50], ![51, 52, 53], ![54, 55, 56], ![57, 58, 59], ![60, 61, 62], ![63, 64, 65], ![66, 67, 68], ![69, 70, 71], ![72, 73, 74], ![75, 76, 77], ![78, 79, 80], ![81, 82, 83], ![84, 85, 86], ![87, 88, 89], ![90, 91, 92], ![93, 94, 95], ![96, 97, 98], ![99, 100, 101], ![102, 103, 104], ![0, 21, 90], ![3, 15, 91], ![6, 12, 92], ![1, 39, 78], ![4, 33, 79], ![7, 30, 80], ![2, 48, 69], ![13, 34, 70], ![16, 31, 71], ![5, 49, 63], ![14, 40, 64], ![22, 32, 65], ![8, 50, 60], ![17, 41, 61], ![23, 35, 62], ![0, 24, 93], ![3, 18, 94], ![9, 12, 95], ![1, 42, 81], ![4, 36, 82], ![10, 30, 83], ![2, 51, 72], ![13, 37, 73], ![19, 31, 74], ![5, 52, 66], ![14, 43, 67], ![25, 32, 68], ![11, 53, 60], ![20, 44, 61], ![26, 38, 62], ![0, 27, 96], ![6, 18, 97], ![9, 15, 98], ![1, 45, 84], ![7, 36, 85], ![10, 33, 86], ![2, 54, 75], ![16, 37, 76], ![19, 34, 77], ![8, 55, 66], ![17, 46, 67], ![28, 35, 68], ![11, 56, 63], ![20, 47, 64], ![29, 38, 65], ![3, 27, 99], ![6, 24, 100], ![9, 21, 101], ![4, 45, 87], ![7, 42, 88], ![10, 39, 89], ![5, 57, 75], ![22, 43, 76], ![25, 40, 77], ![8, 58, 72], ![23, 46, 73], ![28, 41, 74], ![11, 59, 69], ![26, 47, 70], ![29, 44, 71], ![12, 27, 102], ![15, 24, 103], ![18, 21, 104], ![13, 54, 87], ![16, 51, 88], ![19, 48, 89], ![14, 57, 84], ![22, 52, 85], ![25, 49, 86], ![17, 58, 81], ![23, 55, 82], ![28, 50, 83], ![20, 59, 78], ![26, 56, 79], ![29, 53, 80], ![30, 45, 102], ![33, 42, 103], ![36, 39, 104], ![31, 54, 99], ![34, 51, 100], ![37, 48, 101], ![32, 57, 96], ![40, 52, 97], ![43, 49, 98], ![35, 58, 93], ![41, 55, 94], ![46, 50, 95], ![38, 59, 90], ![44, 56, 91], ![47, 53, 92], ![60, 75, 102], ![63, 72, 103], ![66, 69, 104], ![61, 84, 99], ![64, 81, 100], ![67, 78, 101], ![62, 87, 96], ![70, 82, 97], ![73, 79, 98], ![65, 88, 93], ![71, 85, 94], ![76, 80, 95], ![68, 89, 90], ![74, 86, 91], ![77, 83, 92]]

def four (q : Fin 35) (j : Fin 3) : Fin 105 := ⟨q.val * 3 + j.val, by omega⟩

def matching (q : Fin 105) (j : Fin 3) : Fin 105 :=
  rows ⟨35 + q.val, by omega⟩ j

def matchingVertices : Fin 105 → Fin 21 × Fin 21 × Fin 21 :=
  ![(0, 11, 18), (0, 12, 16), (0, 13, 15), (1, 7, 18), (1, 8, 16), (1, 9, 15), (2, 6, 18), (2, 8, 13), (2, 9, 12), (3, 6, 16), (3, 7, 13), (3, 9, 11), (4, 6, 15), (4, 7, 12), (4, 8, 11), (0, 11, 19), (0, 12, 17), (0, 14, 15), (1, 7, 19), (1, 8, 17), (1, 10, 15), (2, 6, 19), (2, 8, 14), (2, 10, 12), (3, 6, 17), (3, 7, 14), (3, 10, 11), (5, 6, 15), (5, 7, 12), (5, 8, 11), (0, 11, 20), (0, 13, 17), (0, 14, 16), (1, 7, 20), (1, 9, 17), (1, 10, 16), (2, 6, 20), (2, 9, 14), (2, 10, 13), (4, 6, 17), (4, 7, 14), (4, 10, 11), (5, 6, 16), (5, 7, 13), (5, 9, 11), (0, 12, 20), (0, 13, 19), (0, 14, 18), (1, 8, 20), (1, 9, 19), (1, 10, 18), (3, 6, 20), (3, 9, 14), (3, 10, 13), (4, 6, 19), (4, 8, 14), (4, 10, 12), (5, 6, 18), (5, 8, 13), (5, 9, 12), (0, 15, 20), (0, 16, 19), (0, 17, 18), (2, 8, 20), (2, 9, 19), (2, 10, 18), (3, 7, 20), (3, 9, 17), (3, 10, 16), (4, 7, 19), (4, 8, 17), (4, 10, 15), (5, 7, 18), (5, 8, 16), (5, 9, 15), (1, 15, 20), (1, 16, 19), (1, 17, 18), (2, 12, 20), (2, 13, 19), (2, 14, 18), (3, 11, 20), (3, 13, 17), (3, 14, 16), (4, 11, 19), (4, 12, 17), (4, 14, 15), (5, 11, 18), (5, 12, 16), (5, 13, 15), (6, 15, 20), (6, 16, 19), (6, 17, 18), (7, 12, 20), (7, 13, 19), (7, 14, 18), (8, 11, 20), (8, 13, 17), (8, 14, 16), (9, 11, 19), (9, 12, 17), (9, 14, 15), (10, 11, 18), (10, 12, 16), (10, 13, 15)]

def rank : Fin 105 → Fin 3 → Fin 3 :=
  ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![1, 0, 0], ![1, 0, 0], ![0, 1, 0], ![1, 0, 0], ![1, 0, 0], ![0, 1, 0], ![1, 0, 0], ![1, 0, 0], ![0, 1, 0], ![1, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![0, 0, 1], ![0, 0, 1], ![2, 0, 0], ![1, 1, 0], ![1, 1, 0], ![2, 0, 0], ![1, 1, 0], ![1, 1, 0], ![2, 0, 0], ![1, 1, 0], ![1, 1, 0], ![1, 0, 1], ![1, 0, 1], ![0, 1, 1], ![1, 0, 1], ![1, 0, 1], ![0, 1, 1], ![2, 1, 0], ![2, 1, 0], ![2, 1, 0], ![2, 1, 0], ![2, 1, 0], ![2, 1, 0], ![2, 0, 1], ![1, 1, 1], ![1, 1, 1], ![2, 0, 1], ![1, 1, 1], ![1, 1, 1], ![2, 0, 1], ![1, 1, 1], ![1, 1, 1], ![2, 2, 0], ![2, 2, 0], ![2, 2, 0], ![2, 1, 1], ![2, 1, 1], ![2, 1, 1], ![2, 1, 1], ![2, 1, 1], ![2, 1, 1], ![2, 1, 1], ![2, 1, 1], ![2, 1, 1], ![2, 1, 1], ![2, 1, 1], ![2, 1, 1], ![2, 2, 1], ![2, 2, 1], ![2, 2, 1], ![2, 2, 1], ![2, 2, 1], ![2, 2, 1], ![2, 2, 1], ![2, 2, 1], ![2, 2, 1], ![2, 2, 1], ![2, 2, 1], ![2, 2, 1], ![2, 2, 1], ![2, 2, 1], ![2, 2, 1], ![2, 2, 2], ![2, 2, 2], ![2, 2, 2], ![2, 2, 2], ![2, 2, 2], ![2, 2, 2], ![2, 2, 2], ![2, 2, 2], ![2, 2, 2], ![2, 2, 2], ![2, 2, 2], ![2, 2, 2], ![2, 2, 2], ![2, 2, 2], ![2, 2, 2]]

def back : Fin 105 → Fin 3 → Fin 105 × Fin 3 :=
  ![![(0, 0), (15, 0), (30, 0)], ![(3, 0), (18, 0), (33, 0)], ![(6, 0), (21, 0), (36, 0)], ![(1, 0), (16, 0), (45, 0)], ![(4, 0), (19, 0), (48, 0)], ![(9, 0), (24, 0), (51, 0)], ![(2, 0), (31, 0), (46, 0)], ![(5, 0), (34, 0), (49, 0)], ![(12, 0), (39, 0), (54, 0)], ![(17, 0), (32, 0), (47, 0)], ![(20, 0), (35, 0), (50, 0)], ![(27, 0), (42, 0), (57, 0)], ![(2, 1), (17, 1), (60, 0)], ![(7, 0), (22, 0), (63, 0)], ![(10, 0), (25, 0), (66, 0)], ![(1, 1), (32, 1), (61, 0)], ![(8, 0), (37, 0), (64, 0)], ![(13, 0), (40, 0), (69, 0)], ![(16, 1), (31, 1), (62, 0)], ![(23, 0), (38, 0), (65, 0)], ![(28, 0), (43, 0), (72, 0)], ![(0, 1), (47, 1), (62, 1)], ![(11, 0), (52, 0), (67, 0)], ![(14, 0), (55, 0), (70, 0)], ![(15, 1), (46, 1), (61, 1)], ![(26, 0), (53, 0), (68, 0)], ![(29, 0), (58, 0), (73, 0)], ![(30, 1), (45, 1), (60, 1)], ![(41, 0), (56, 0), (71, 0)], ![(44, 0), (59, 0), (74, 0)], ![(5, 1), (20, 1), (75, 0)], ![(8, 1), (23, 1), (78, 0)], ![(11, 1), (26, 1), (81, 0)], ![(4, 1), (35, 1), (76, 0)], ![(7, 1), (38, 1), (79, 0)], ![(14, 1), (41, 1), (84, 0)], ![(19, 1), (34, 1), (77, 0)], ![(22, 1), (37, 1), (80, 0)], ![(29, 1), (44, 1), (87, 0)], ![(3, 1), (50, 1), (77, 1)], ![(10, 1), (53, 1), (82, 0)], ![(13, 1), (56, 1), (85, 0)], ![(18, 1), (49, 1), (76, 1)], ![(25, 1), (52, 1), (83, 0)], ![(28, 1), (59, 1), (88, 0)], ![(33, 1), (48, 1), (75, 1)], ![(40, 1), (55, 1), (86, 0)], ![(43, 1), (58, 1), (89, 0)], ![(6, 1), (65, 1), (80, 1)], ![(9, 1), (68, 1), (83, 1)], ![(12, 1), (71, 1), (86, 1)], ![(21, 1), (64, 1), (79, 1)], ![(24, 1), (67, 1), (82, 1)], ![(27, 1), (74, 1), (89, 1)], ![(36, 1), (63, 1), (78, 1)], ![(39, 1), (70, 1), (85, 1)], ![(42, 1), (73, 1), (88, 1)], ![(51, 1), (66, 1), (81, 1)], ![(54, 1), (69, 1), (84, 1)], ![(57, 1), (72, 1), (87, 1)], ![(12, 2), (27, 2), (90, 0)], ![(13, 2), (28, 2), (93, 0)], ![(14, 2), (29, 2), (96, 0)], ![(9, 2), (42, 2), (91, 0)], ![(10, 2), (43, 2), (94, 0)], ![(11, 2), (44, 2), (99, 0)], ![(24, 2), (39, 2), (92, 0)], ![(25, 2), (40, 2), (95, 0)], ![(26, 2), (41, 2), (102, 0)], ![(6, 2), (57, 2), (92, 1)], ![(7, 2), (58, 2), (97, 0)], ![(8, 2), (59, 2), (100, 0)], ![(21, 2), (54, 2), (91, 1)], ![(22, 2), (55, 2), (98, 0)], ![(23, 2), (56, 2), (103, 0)], ![(36, 2), (51, 2), (90, 1)], ![(37, 2), (52, 2), (101, 0)], ![(38, 2), (53, 2), (104, 0)], ![(3, 2), (72, 2), (95, 1)], ![(4, 2), (73, 2), (98, 1)], ![(5, 2), (74, 2), (101, 1)], ![(18, 2), (69, 2), (94, 1)], ![(19, 2), (70, 2), (97, 1)], ![(20, 2), (71, 2), (104, 1)], ![(33, 2), (66, 2), (93, 1)], ![(34, 2), (67, 2), (100, 1)], ![(35, 2), (68, 2), (103, 1)], ![(48, 2), (63, 2), (96, 1)], ![(49, 2), (64, 2), (99, 1)], ![(50, 2), (65, 2), (102, 1)], ![(0, 2), (87, 2), (102, 2)], ![(1, 2), (88, 2), (103, 2)], ![(2, 2), (89, 2), (104, 2)], ![(15, 2), (84, 2), (99, 2)], ![(16, 2), (85, 2), (100, 2)], ![(17, 2), (86, 2), (101, 2)], ![(30, 2), (81, 2), (96, 2)], ![(31, 2), (82, 2), (97, 2)], ![(32, 2), (83, 2), (98, 2)], ![(45, 2), (78, 2), (93, 2)], ![(46, 2), (79, 2), (94, 2)], ![(47, 2), (80, 2), (95, 2)], ![(60, 2), (75, 2), (90, 2)], ![(61, 2), (76, 2), (91, 2)], ![(62, 2), (77, 2), (92, 2)]]

def split (e : Fin 105) : Fin 35 × Fin 3 :=
  (⟨e.val / 3, by omega⟩, ⟨e.val % 3, by omega⟩)

def forward (p : Fin 105 × Fin 3) : Fin 35 × Fin 3 × Fin 3 :=
  ((split (matching p.1 p.2)).1, (split (matching p.1 p.2)).2, rank p.1 p.2)

def backward (p : Fin 35 × Fin 3 × Fin 3) : Fin 105 × Fin 3 :=
  back (four p.1 p.2.1) p.2.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem matchingEquiv_left : ∀ p, backward (forward p) = p := by
  rintro ⟨x, j⟩
  fin_cases x <;> revert j <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem matchingEquiv_right : ∀ p, forward (backward p) = p := by
  rintro ⟨q, j, r⟩
  fin_cases q <;> revert j r <;> decide +kernel

def matchingEquiv : Fin 105 × Fin 3 ≃ Fin 35 × Fin 3 × Fin 3 :=
  ⟨forward, backward, matchingEquiv_left, matchingEquiv_right⟩

private theorem four_split (e : Fin 105) : four (split e).1 (split e).2 = e := by
  apply Fin.ext
  change (e.val / 3) * 3 + e.val % 3 = e.val
  omega

private def weight (b : Bool) : Nat := if b then 1 else 0

def One (x y z : Bool) : Prop :=
  (x = true ∧ y = false ∧ z = false) ∨
  (x = false ∧ y = true ∧ z = false) ∨
  (x = false ∧ y = false ∧ z = true)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem impossible (a : Fin 105 → Bool)
    (h : ∀ i : Fin 140, One (a (rows i 0)) (a (rows i 1)) (a (rows i 2))) : False := by
  have row0 : One (a 0) (a 1) (a 2) := h 0
  have row1 : One (a 3) (a 4) (a 5) := h 1
  have row2 : One (a 6) (a 7) (a 8) := h 2
  have row4 : One (a 12) (a 13) (a 14) := h 4
  have row5 : One (a 15) (a 16) (a 17) := h 5
  have row6 : One (a 18) (a 19) (a 20) := h 6
  have row7 : One (a 21) (a 22) (a 23) := h 7
  have row8 : One (a 24) (a 25) (a 26) := h 8
  have row9 : One (a 27) (a 28) (a 29) := h 9
  have row10 : One (a 30) (a 31) (a 32) := h 10
  have row11 : One (a 33) (a 34) (a 35) := h 11
  have row12 : One (a 36) (a 37) (a 38) := h 12
  have row13 : One (a 39) (a 40) (a 41) := h 13
  have row14 : One (a 42) (a 43) (a 44) := h 14
  have row15 : One (a 45) (a 46) (a 47) := h 15
  have row16 : One (a 48) (a 49) (a 50) := h 16
  have row17 : One (a 51) (a 52) (a 53) := h 17
  have row18 : One (a 54) (a 55) (a 56) := h 18
  have row19 : One (a 57) (a 58) (a 59) := h 19
  have row20 : One (a 60) (a 61) (a 62) := h 20
  have row21 : One (a 63) (a 64) (a 65) := h 21
  have row22 : One (a 66) (a 67) (a 68) := h 22
  have row24 : One (a 72) (a 73) (a 74) := h 24
  have row25 : One (a 75) (a 76) (a 77) := h 25
  have row27 : One (a 81) (a 82) (a 83) := h 27
  have row28 : One (a 84) (a 85) (a 86) := h 28
  have row29 : One (a 87) (a 88) (a 89) := h 29
  have row31 : One (a 93) (a 94) (a 95) := h 31
  have row32 : One (a 96) (a 97) (a 98) := h 32
  have row33 : One (a 99) (a 100) (a 101) := h 33
  have row34 : One (a 102) (a 103) (a 104) := h 34
  have row35 : One (a 0) (a 21) (a 90) := h 35
  have row38 : One (a 1) (a 39) (a 78) := h 38
  have row41 : One (a 2) (a 48) (a 69) := h 41
  have row44 : One (a 5) (a 49) (a 63) := h 44
  have row45 : One (a 14) (a 40) (a 64) := h 45
  have row46 : One (a 22) (a 32) (a 65) := h 46
  have row47 : One (a 8) (a 50) (a 60) := h 47
  have row48 : One (a 17) (a 41) (a 61) := h 48
  have row49 : One (a 23) (a 35) (a 62) := h 49
  have row50 : One (a 0) (a 24) (a 93) := h 50
  have row51 : One (a 3) (a 18) (a 94) := h 51
  have row52 : One (a 9) (a 12) (a 95) := h 52
  have row53 : One (a 1) (a 42) (a 81) := h 53
  have row54 : One (a 4) (a 36) (a 82) := h 54
  have row56 : One (a 2) (a 51) (a 72) := h 56
  have row60 : One (a 14) (a 43) (a 67) := h 60
  have row61 : One (a 25) (a 32) (a 68) := h 61
  have row65 : One (a 0) (a 27) (a 96) := h 65
  have row66 : One (a 6) (a 18) (a 97) := h 66
  have row67 : One (a 9) (a 15) (a 98) := h 67
  have row68 : One (a 1) (a 45) (a 84) := h 68
  have row69 : One (a 7) (a 36) (a 85) := h 69
  have row71 : One (a 2) (a 54) (a 75) := h 71
  have row75 : One (a 17) (a 46) (a 67) := h 75
  have row76 : One (a 28) (a 35) (a 68) := h 76
  have row80 : One (a 3) (a 27) (a 99) := h 80
  have row81 : One (a 6) (a 24) (a 100) := h 81
  have row82 : One (a 9) (a 21) (a 101) := h 82
  have row83 : One (a 4) (a 45) (a 87) := h 83
  have row84 : One (a 7) (a 42) (a 88) := h 84
  have row86 : One (a 5) (a 57) (a 75) := h 86
  have row87 : One (a 22) (a 43) (a 76) := h 87
  have row88 : One (a 25) (a 40) (a 77) := h 88
  have row89 : One (a 8) (a 58) (a 72) := h 89
  have row90 : One (a 23) (a 46) (a 73) := h 90
  have row91 : One (a 28) (a 41) (a 74) := h 91
  have row92 : One (a 11) (a 59) (a 69) := h 92
  have row95 : One (a 12) (a 27) (a 102) := h 95
  have row96 : One (a 15) (a 24) (a 103) := h 96
  have row97 : One (a 18) (a 21) (a 104) := h 97
  have row98 : One (a 13) (a 54) (a 87) := h 98
  have row99 : One (a 16) (a 51) (a 88) := h 99
  have row101 : One (a 14) (a 57) (a 84) := h 101
  have row102 : One (a 22) (a 52) (a 85) := h 102
  have row103 : One (a 25) (a 49) (a 86) := h 103
  have row104 : One (a 17) (a 58) (a 81) := h 104
  have row105 : One (a 23) (a 55) (a 82) := h 105
  have row106 : One (a 28) (a 50) (a 83) := h 106
  have row107 : One (a 20) (a 59) (a 78) := h 107
  have row110 : One (a 30) (a 45) (a 102) := h 110
  have row111 : One (a 33) (a 42) (a 103) := h 111
  have row112 : One (a 36) (a 39) (a 104) := h 112
  have row113 : One (a 31) (a 54) (a 99) := h 113
  have row114 : One (a 34) (a 51) (a 100) := h 114
  have row116 : One (a 32) (a 57) (a 96) := h 116
  have row117 : One (a 40) (a 52) (a 97) := h 117
  have row118 : One (a 43) (a 49) (a 98) := h 118
  have row119 : One (a 35) (a 58) (a 93) := h 119
  have row120 : One (a 41) (a 55) (a 94) := h 120
  have row121 : One (a 46) (a 50) (a 95) := h 121
  have row122 : One (a 38) (a 59) (a 90) := h 122
  have row125 : One (a 60) (a 75) (a 102) := h 125
  have row126 : One (a 63) (a 72) (a 103) := h 126
  have row127 : One (a 66) (a 69) (a 104) := h 127
  have row128 : One (a 61) (a 84) (a 99) := h 128
  have row129 : One (a 64) (a 81) (a 100) := h 129
  have row130 : One (a 67) (a 78) (a 101) := h 130
  have row131 : One (a 62) (a 87) (a 96) := h 131
  have row132 : One (a 70) (a 82) (a 97) := h 132
  have row133 : One (a 73) (a 79) (a 98) := h 133
  have row134 : One (a 65) (a 88) (a 93) := h 134
  have row135 : One (a 71) (a 85) (a 94) := h 135
  have row136 : One (a 76) (a 80) (a 95) := h 136
  have row137 : One (a 68) (a 89) (a 90) := h 137
  have row138 : One (a 74) (a 86) (a 91) := h 138
  have row139 : One (a 77) (a 83) (a 92) := h 139
  rcases row0 with ⟨v0_0, v1_1, v2_2⟩ | ⟨v0_0, v1_1, v2_2⟩ | ⟨v0_0, v1_1, v2_2⟩
  · have pair_5 : a 21 = false ∧ a 90 = false := by simpa [One, v0_0] using row35
    obtain ⟨v21_3, v90_4⟩ := pair_5
    have pair_7 : a 24 = false ∧ a 93 = false := by simpa [One, v0_0] using row50
    obtain ⟨v24_5, v93_6⟩ := pair_7
    have pair_9 : a 27 = false ∧ a 96 = false := by simpa [One, v0_0] using row65
    obtain ⟨v27_7, v96_8⟩ := pair_9
    rcases row7 with ⟨v21_9, v22_10, v23_11⟩ | ⟨v21_9, v22_10, v23_11⟩ | ⟨v21_9, v22_10, v23_11⟩
    · simp [v21_3] at v21_9
    · have pair_14 : a 32 = false ∧ a 65 = false := by simpa [One, v22_10] using row46
      obtain ⟨v32_12, v65_13⟩ := pair_14
      have pair_16 : a 43 = false ∧ a 76 = false := by simpa [One, v22_10] using row87
      obtain ⟨v43_14, v76_15⟩ := pair_16
      have pair_18 : a 52 = false ∧ a 85 = false := by simpa [One, v22_10] using row102
      obtain ⟨v52_16, v85_17⟩ := pair_18
      have v57_18 : a 57 = true := by simpa [One, v32_12, v96_8] using row116
      have v88_19 : a 88 = true := by simpa [One, v65_13, v93_6] using row134
      have pair_22 : a 58 = false ∧ a 59 = false := by simpa [One, v57_18] using row19
      obtain ⟨v58_20, v59_21⟩ := pair_22
      have pair_24 : a 87 = false ∧ a 89 = false := by simpa [One, v88_19] using row29
      obtain ⟨v87_22, v89_23⟩ := pair_24
      have pair_26 : a 7 = false ∧ a 42 = false := by simpa [One, v88_19] using row84
      obtain ⟨v7_24, v42_25⟩ := pair_26
      have pair_28 : a 5 = false ∧ a 75 = false := by simpa [One, v57_18] using row86
      obtain ⟨v5_26, v75_27⟩ := pair_28
      have pair_30 : a 16 = false ∧ a 51 = false := by simpa [One, v88_19] using row99
      obtain ⟨v16_28, v51_29⟩ := pair_30
      have pair_32 : a 14 = false ∧ a 84 = false := by simpa [One, v57_18] using row101
      obtain ⟨v14_30, v84_31⟩ := pair_32
      have v35_32 : a 35 = true := by simpa [One, v58_20, v93_6] using row119
      have v38_33 : a 38 = true := by simpa [One, v59_21, v90_4] using row122
      have v62_34 : a 62 = true := by simpa [One, v87_22, v96_8] using row131
      have v68_35 : a 68 = true := by simpa [One, v89_23, v90_4] using row137
      have pair_38 : a 33 = false ∧ a 34 = false := by simpa [One, v35_32] using row11
      obtain ⟨v33_36, v34_37⟩ := pair_38
      have pair_40 : a 36 = false ∧ a 37 = false := by simpa [One, v38_33] using row12
      obtain ⟨v36_38, v37_39⟩ := pair_40
      have v44_40 : a 44 = true := by simpa [One, v42_25, v43_14] using row14
      have v53_41 : a 53 = true := by simpa [One, v51_29, v52_16] using row17
      have pair_44 : a 60 = false ∧ a 61 = false := by simpa [One, v62_34] using row20
      obtain ⟨v60_42, v61_43⟩ := pair_44
      have pair_46 : a 66 = false ∧ a 67 = false := by simpa [One, v68_35] using row22
      obtain ⟨v66_44, v67_45⟩ := pair_46
      have v77_46 : a 77 = true := by simpa [One, v75_27, v76_15] using row25
      have v86_47 : a 86 = true := by simpa [One, v84_31, v85_17] using row28
      have contradiction := row49
      simp [One, v23_11, v35_32, v62_34] at contradiction
    · have pair_50 : a 35 = false ∧ a 62 = false := by simpa [One, v23_11] using row49
      obtain ⟨v35_48, v62_49⟩ := pair_50
      have pair_52 : a 46 = false ∧ a 73 = false := by simpa [One, v23_11] using row90
      obtain ⟨v46_50, v73_51⟩ := pair_52
      have pair_54 : a 55 = false ∧ a 82 = false := by simpa [One, v23_11] using row105
      obtain ⟨v55_52, v82_53⟩ := pair_54
      have v58_54 : a 58 = true := by simpa [One, v35_48, v93_6] using row119
      have v87_55 : a 87 = true := by simpa [One, v62_49, v96_8] using row131
      have pair_58 : a 57 = false ∧ a 59 = false := by simpa [One, v58_54] using row19
      obtain ⟨v57_56, v59_57⟩ := pair_58
      have pair_60 : a 88 = false ∧ a 89 = false := by simpa [One, v87_55] using row29
      obtain ⟨v88_58, v89_59⟩ := pair_60
      have pair_62 : a 4 = false ∧ a 45 = false := by simpa [One, v87_55] using row83
      obtain ⟨v4_60, v45_61⟩ := pair_62
      have pair_64 : a 8 = false ∧ a 72 = false := by simpa [One, v58_54] using row89
      obtain ⟨v8_62, v72_63⟩ := pair_64
      have pair_66 : a 13 = false ∧ a 54 = false := by simpa [One, v87_55] using row98
      obtain ⟨v13_64, v54_65⟩ := pair_66
      have pair_68 : a 17 = false ∧ a 81 = false := by simpa [One, v58_54] using row104
      obtain ⟨v17_66, v81_67⟩ := pair_68
      have v32_68 : a 32 = true := by simpa [One, v57_56, v96_8] using row116
      have v38_69 : a 38 = true := by simpa [One, v59_57, v90_4] using row122
      have v65_70 : a 65 = true := by simpa [One, v88_58, v93_6] using row134
      have v68_71 : a 68 = true := by simpa [One, v89_59, v90_4] using row137
      have pair_74 : a 30 = false ∧ a 31 = false := by simpa [One, v32_68] using row10
      obtain ⟨v30_72, v31_73⟩ := pair_74
      have pair_76 : a 36 = false ∧ a 37 = false := by simpa [One, v38_69] using row12
      obtain ⟨v36_74, v37_75⟩ := pair_76
      have v47_76 : a 47 = true := by simpa [One, v45_61, v46_50] using row15
      have v56_77 : a 56 = true := by simpa [One, v54_65, v55_52] using row18
      have pair_80 : a 63 = false ∧ a 64 = false := by simpa [One, v65_70] using row21
      obtain ⟨v63_78, v64_79⟩ := pair_80
      have pair_82 : a 66 = false ∧ a 67 = false := by simpa [One, v68_71] using row22
      obtain ⟨v66_80, v67_81⟩ := pair_82
      have v74_82 : a 74 = true := by simpa [One, v72_63, v73_51] using row24
      have v83_83 : a 83 = true := by simpa [One, v81_67, v82_53] using row27
      have contradiction := row46
      simp [One, v22_10, v32_68, v65_70] at contradiction
  · have pair_86 : a 39 = false ∧ a 78 = false := by simpa [One, v1_1] using row38
    obtain ⟨v39_84, v78_85⟩ := pair_86
    have pair_88 : a 42 = false ∧ a 81 = false := by simpa [One, v1_1] using row53
    obtain ⟨v42_86, v81_87⟩ := pair_88
    have pair_90 : a 45 = false ∧ a 84 = false := by simpa [One, v1_1] using row68
    obtain ⟨v45_88, v84_89⟩ := pair_90
    rcases row13 with ⟨v39_90, v40_91, v41_92⟩ | ⟨v39_90, v40_91, v41_92⟩ | ⟨v39_90, v40_91, v41_92⟩
    · simp [v39_84] at v39_90
    · have pair_95 : a 14 = false ∧ a 64 = false := by simpa [One, v40_91] using row45
      obtain ⟨v14_93, v64_94⟩ := pair_95
      have pair_97 : a 25 = false ∧ a 77 = false := by simpa [One, v40_91] using row88
      obtain ⟨v25_95, v77_96⟩ := pair_97
      have v57_97 : a 57 = true := by simpa [One, v14_93, v84_89] using row101
      have pair_100 : a 32 = false ∧ a 96 = false := by simpa [One, v57_97] using row116
      obtain ⟨v32_98, v96_99⟩ := pair_100
      have pair_102 : a 52 = false ∧ a 97 = false := by simpa [One, v40_91] using row117
      obtain ⟨v52_100, v97_101⟩ := pair_102
      have v100_102 : a 100 = true := by simpa [One, v64_94, v81_87] using row129
      have pair_105 : a 58 = false ∧ a 59 = false := by simpa [One, v57_97] using row19
      obtain ⟨v58_103, v59_104⟩ := pair_105
      have v98_105 : a 98 = true := by simpa [One, v96_99, v97_101] using row32
      have pair_108 : a 99 = false ∧ a 101 = false := by simpa [One, v100_102] using row33
      obtain ⟨v99_106, v101_107⟩ := pair_108
      have v68_108 : a 68 = true := by simpa [One, v25_95, v32_98] using row61
      have v27_109 : a 27 = true := by simpa [One, v0_0, v96_99] using row65
      have pair_112 : a 9 = false ∧ a 15 = false := by simpa [One, v98_105] using row67
      obtain ⟨v9_110, v15_111⟩ := pair_112
      have pair_114 : a 28 = false ∧ a 35 = false := by simpa [One, v68_108] using row76
      obtain ⟨v28_112, v35_113⟩ := pair_114
      have v3_114 : a 3 = false := by simpa [One, v27_109, v99_106] using row80
      have pair_117 : a 6 = false ∧ a 24 = false := by simpa [One, v100_102] using row81
      obtain ⟨v6_115, v24_116⟩ := pair_117
      have v21_117 : a 21 = true := by simpa [One, v9_110, v101_107] using row82
      have pair_120 : a 5 = false ∧ a 75 = false := by simpa [One, v57_97] using row86
      obtain ⟨v5_118, v75_119⟩ := pair_120
      have v74_120 : a 74 = true := by simpa [One, v28_112, v41_92] using row91
      have pair_123 : a 12 = false ∧ a 102 = false := by simpa [One, v27_109] using row95
      obtain ⟨v12_121, v102_122⟩ := pair_123
      have v103_123 : a 103 = true := by simpa [One, v15_111, v24_116] using row96
      have pair_126 : a 18 = false ∧ a 104 = false := by simpa [One, v21_117] using row97
      obtain ⟨v18_124, v104_125⟩ := pair_126
      have v17_126 : a 17 = true := by simpa [One, v58_103, v81_87] using row104
      have v20_127 : a 20 = true := by simpa [One, v59_104, v78_85] using row107
      have v30_128 : a 30 = true := by simpa [One, v45_88, v102_122] using row110
      have v33_129 : a 33 = false := by simpa [One, v42_86, v103_123] using row111
      have v36_130 : a 36 = true := by simpa [One, v39_90, v104_125] using row112
      have pair_133 : a 34 = false ∧ a 51 = false := by simpa [One, v100_102] using row114
      obtain ⟨v34_131, v51_132⟩ := pair_133
      have pair_135 : a 43 = false ∧ a 49 = false := by simpa [One, v98_105] using row118
      obtain ⟨v43_133, v49_134⟩ := pair_135
      have v93_135 : a 93 = true := by simpa [One, v35_113, v58_103] using row119
      have v60_136 : a 60 = true := by simpa [One, v75_119, v102_122] using row125
      have pair_139 : a 63 = false ∧ a 72 = false := by simpa [One, v103_123] using row126
      obtain ⟨v63_137, v72_138⟩ := pair_139
      have v61_139 : a 61 = true := by simpa [One, v84_89, v99_106] using row128
      have v67_140 : a 67 = true := by simpa [One, v78_85, v101_107] using row130
      have pair_143 : a 73 = false ∧ a 79 = false := by simpa [One, v98_105] using row133
      obtain ⟨v73_141, v79_142⟩ := pair_143
      have pair_145 : a 65 = false ∧ a 88 = false := by simpa [One, v93_135] using row134
      obtain ⟨v65_143, v88_144⟩ := pair_145
      have pair_147 : a 89 = false ∧ a 90 = false := by simpa [One, v68_108] using row137
      obtain ⟨v89_145, v90_146⟩ := pair_147
      have pair_149 : a 86 = false ∧ a 91 = false := by simpa [One, v74_120] using row138
      obtain ⟨v86_147, v91_148⟩ := pair_149
      have v4_149 : a 4 = true := by simpa [One, v3_114, v5_118] using row1
      have v13_150 : a 13 = true := by simpa [One, v12_121, v14_93] using row4
      have v16_151 : a 16 = false := by simpa [One, v15_111, v17_126] using row5
      have v19_152 : a 19 = false := by simpa [One, v18_124, v20_127] using row6
      have pair_155 : a 22 = false ∧ a 23 = false := by simpa [One, v21_117] using row7
      obtain ⟨v22_153, v23_154⟩ := pair_155
      have v26_155 : a 26 = true := by simpa [One, v24_116, v25_95] using row8
      have v29_156 : a 29 = false := by simpa [One, v27_109, v28_112] using row9
      have v31_157 : a 31 = false := by simpa [One, v30_128, v32_98] using row10
      have contradiction := row11
      simp [One, v33_129, v34_131, v35_113] at contradiction
    · have pair_160 : a 17 = false ∧ a 61 = false := by simpa [One, v41_92] using row48
      obtain ⟨v17_158, v61_159⟩ := pair_160
      have pair_162 : a 28 = false ∧ a 74 = false := by simpa [One, v41_92] using row91
      obtain ⟨v28_160, v74_161⟩ := pair_162
      have v58_162 : a 58 = true := by simpa [One, v17_158, v81_87] using row104
      have pair_165 : a 35 = false ∧ a 93 = false := by simpa [One, v58_162] using row119
      obtain ⟨v35_163, v93_164⟩ := pair_165
      have pair_167 : a 55 = false ∧ a 94 = false := by simpa [One, v41_92] using row120
      obtain ⟨v55_165, v94_166⟩ := pair_167
      have v99_167 : a 99 = true := by simpa [One, v61_159, v84_89] using row128
      have pair_170 : a 57 = false ∧ a 59 = false := by simpa [One, v58_162] using row19
      obtain ⟨v57_168, v59_169⟩ := pair_170
      have v95_170 : a 95 = true := by simpa [One, v93_164, v94_166] using row31
      have pair_173 : a 100 = false ∧ a 101 = false := by simpa [One, v99_167] using row33
      obtain ⟨v100_171, v101_172⟩ := pair_173
      have v24_173 : a 24 = true := by simpa [One, v0_0, v93_164] using row50
      have pair_176 : a 9 = false ∧ a 12 = false := by simpa [One, v95_170] using row52
      obtain ⟨v9_174, v12_175⟩ := pair_176
      have v68_176 : a 68 = true := by simpa [One, v28_160, v35_163] using row76
      have pair_179 : a 3 = false ∧ a 27 = false := by simpa [One, v99_167] using row80
      obtain ⟨v3_177, v27_178⟩ := pair_179
      have v6_179 : a 6 = false := by simpa [One, v24_173, v100_171] using row81
      have v21_180 : a 21 = true := by simpa [One, v9_174, v101_172] using row82
      have pair_183 : a 8 = false ∧ a 72 = false := by simpa [One, v58_162] using row89
      obtain ⟨v8_181, v72_182⟩ := pair_183
      have v102_183 : a 102 = true := by simpa [One, v12_175, v27_178] using row95
      have pair_186 : a 15 = false ∧ a 103 = false := by simpa [One, v24_173] using row96
      obtain ⟨v15_184, v103_185⟩ := pair_186
      have pair_188 : a 18 = false ∧ a 104 = false := by simpa [One, v21_180] using row97
      obtain ⟨v18_186, v104_187⟩ := pair_188
      have v14_188 : a 14 = true := by simpa [One, v57_168, v84_89] using row101
      have v20_189 : a 20 = true := by simpa [One, v59_169, v78_85] using row107
      have v30_190 : a 30 = false := by simpa [One, v45_88, v102_183] using row110
      have v33_191 : a 33 = true := by simpa [One, v42_86, v103_185] using row111
      have v36_192 : a 36 = true := by simpa [One, v39_90, v104_187] using row112
      have pair_195 : a 31 = false ∧ a 54 = false := by simpa [One, v99_167] using row113
      obtain ⟨v31_193, v54_194⟩ := pair_195
      have pair_197 : a 46 = false ∧ a 50 = false := by simpa [One, v95_170] using row121
      obtain ⟨v46_195, v50_196⟩ := pair_197
      have pair_199 : a 60 = false ∧ a 75 = false := by simpa [One, v102_183] using row125
      obtain ⟨v60_197, v75_198⟩ := pair_199
      have v63_199 : a 63 = true := by simpa [One, v72_182, v103_185] using row126
      have v64_200 : a 64 = true := by simpa [One, v81_87, v100_171] using row129
      have v67_201 : a 67 = true := by simpa [One, v78_85, v101_172] using row130
      have pair_204 : a 76 = false ∧ a 80 = false := by simpa [One, v95_170] using row136
      obtain ⟨v76_202, v80_203⟩ := pair_204
      have pair_206 : a 89 = false ∧ a 90 = false := by simpa [One, v68_176] using row137
      obtain ⟨v89_204, v90_205⟩ := pair_206
      have v7_206 : a 7 = true := by simpa [One, v6_179, v8_181] using row2
      have v13_207 : a 13 = false := by simpa [One, v12_175, v14_188] using row4
      have v16_208 : a 16 = true := by simpa [One, v15_184, v17_158] using row5
      have v19_209 : a 19 = false := by simpa [One, v18_186, v20_189] using row6
      have pair_212 : a 22 = false ∧ a 23 = false := by simpa [One, v21_180] using row7
      obtain ⟨v22_210, v23_211⟩ := pair_212
      have pair_214 : a 25 = false ∧ a 26 = false := by simpa [One, v24_173] using row8
      obtain ⟨v25_212, v26_213⟩ := pair_214
      have v29_214 : a 29 = true := by simpa [One, v27_178, v28_160] using row9
      have v32_215 : a 32 = true := by simpa [One, v30_190, v31_193] using row10
      have v34_216 : a 34 = false := by simpa [One, v33_191, v35_163] using row11
      have pair_219 : a 37 = false ∧ a 38 = false := by simpa [One, v36_192] using row12
      obtain ⟨v37_217, v38_218⟩ := pair_219
      have v47_219 : a 47 = true := by simpa [One, v45_88, v46_195] using row15
      have v56_220 : a 56 = true := by simpa [One, v54_194, v55_165] using row18
      have v62_221 : a 62 = true := by simpa [One, v60_197, v61_159] using row20
      have contradiction := row21
      simp [One, v63_199, v64_200] at contradiction
  · have pair_224 : a 48 = false ∧ a 69 = false := by simpa [One, v2_2] using row41
    obtain ⟨v48_222, v69_223⟩ := pair_224
    have pair_226 : a 51 = false ∧ a 72 = false := by simpa [One, v2_2] using row56
    obtain ⟨v51_224, v72_225⟩ := pair_226
    have pair_228 : a 54 = false ∧ a 75 = false := by simpa [One, v2_2] using row71
    obtain ⟨v54_226, v75_227⟩ := pair_228
    rcases row16 with ⟨v48_228, v49_229, v50_230⟩ | ⟨v48_228, v49_229, v50_230⟩ | ⟨v48_228, v49_229, v50_230⟩
    · simp [v48_222] at v48_228
    · have pair_233 : a 5 = false ∧ a 63 = false := by simpa [One, v49_229] using row44
      obtain ⟨v5_231, v63_232⟩ := pair_233
      have v57_233 : a 57 = true := by simpa [One, v5_231, v75_227] using row86
      have pair_236 : a 14 = false ∧ a 84 = false := by simpa [One, v57_233] using row101
      obtain ⟨v14_234, v84_235⟩ := pair_236
      have pair_238 : a 25 = false ∧ a 86 = false := by simpa [One, v49_229] using row103
      obtain ⟨v25_236, v86_237⟩ := pair_238
      have pair_240 : a 32 = false ∧ a 96 = false := by simpa [One, v57_233] using row116
      obtain ⟨v32_238, v96_239⟩ := pair_240
      have pair_242 : a 43 = false ∧ a 98 = false := by simpa [One, v49_229] using row118
      obtain ⟨v43_240, v98_241⟩ := pair_242
      have v103_242 : a 103 = true := by simpa [One, v63_232, v72_225] using row126
      have pair_245 : a 58 = false ∧ a 59 = false := by simpa [One, v57_233] using row19
      obtain ⟨v58_243, v59_244⟩ := pair_245
      have v85_245 : a 85 = true := by simpa [One, v84_235, v86_237] using row28
      have v97_246 : a 97 = true := by simpa [One, v96_239, v98_241] using row32
      have pair_249 : a 102 = false ∧ a 104 = false := by simpa [One, v103_242] using row34
      obtain ⟨v102_247, v104_248⟩ := pair_249
      have v67_249 : a 67 = true := by simpa [One, v14_234, v43_240] using row60
      have v68_250 : a 68 = true := by simpa [One, v25_236, v32_238] using row61
      have v27_251 : a 27 = true := by simpa [One, v0_0, v96_239] using row65
      have pair_254 : a 6 = false ∧ a 18 = false := by simpa [One, v97_246] using row66
      obtain ⟨v6_252, v18_253⟩ := pair_254
      have v45_254 : a 45 = true := by simpa [One, v1_1, v84_235] using row68
      have pair_257 : a 7 = false ∧ a 36 = false := by simpa [One, v85_245] using row69
      obtain ⟨v7_255, v36_256⟩ := pair_257
      have pair_259 : a 17 = false ∧ a 46 = false := by simpa [One, v67_249] using row75
      obtain ⟨v17_257, v46_258⟩ := pair_259
      have pair_261 : a 28 = false ∧ a 35 = false := by simpa [One, v68_250] using row76
      obtain ⟨v28_259, v35_260⟩ := pair_261
      have pair_263 : a 3 = false ∧ a 99 = false := by simpa [One, v27_251] using row80
      obtain ⟨v3_261, v99_262⟩ := pair_263
      have pair_265 : a 4 = false ∧ a 87 = false := by simpa [One, v45_254] using row83
      obtain ⟨v4_263, v87_264⟩ := pair_265
      have v8_265 : a 8 = true := by simpa [One, v58_243, v72_225] using row89
      have v11_266 : a 11 = true := by simpa [One, v59_244, v69_223] using row92
      have v12_267 : a 12 = false := by simpa [One, v27_251, v102_247] using row95
      have pair_270 : a 15 = false ∧ a 24 = false := by simpa [One, v103_242] using row96
      obtain ⟨v15_268, v24_269⟩ := pair_270
      have v21_270 : a 21 = true := by simpa [One, v18_253, v104_248] using row97
      have v13_271 : a 13 = true := by simpa [One, v54_226, v87_264] using row98
      have pair_274 : a 22 = false ∧ a 52 = false := by simpa [One, v85_245] using row102
      obtain ⟨v22_272, v52_273⟩ := pair_274
      have v81_274 : a 81 = true := by simpa [One, v17_257, v58_243] using row104
      have v83_275 : a 83 = true := by simpa [One, v28_259, v50_230] using row106
      have v30_276 : a 30 = false := by simpa [One, v45_254, v102_247] using row110
      have pair_279 : a 33 = false ∧ a 42 = false := by simpa [One, v103_242] using row111
      obtain ⟨v33_277, v42_278⟩ := pair_279
      have v39_279 : a 39 = true := by simpa [One, v36_256, v104_248] using row112
      have v31_280 : a 31 = true := by simpa [One, v54_226, v99_262] using row113
      have v40_281 : a 40 = false := by simpa [One, v52_273, v97_246] using row117
      have v93_282 : a 93 = true := by simpa [One, v35_260, v58_243] using row119
      have v95_283 : a 95 = true := by simpa [One, v46_258, v50_230] using row121
      have v60_284 : a 60 = true := by simpa [One, v75_227, v102_247] using row125
      have v66_285 : a 66 = true := by simpa [One, v69_223, v104_248] using row127
      have v61_286 : a 61 = true := by simpa [One, v84_235, v99_262] using row128
      have pair_289 : a 64 = false ∧ a 100 = false := by simpa [One, v81_274] using row129
      obtain ⟨v64_287, v100_288⟩ := pair_289
      have pair_291 : a 78 = false ∧ a 101 = false := by simpa [One, v67_249] using row130
      obtain ⟨v78_289, v101_290⟩ := pair_291
      have v62_291 : a 62 = true := by simpa [One, v87_264, v96_239] using row131
      have pair_294 : a 70 = false ∧ a 82 = false := by simpa [One, v97_246] using row132
      obtain ⟨v70_292, v82_293⟩ := pair_294
      have pair_296 : a 65 = false ∧ a 88 = false := by simpa [One, v93_282] using row134
      obtain ⟨v65_294, v88_295⟩ := pair_296
      have pair_298 : a 71 = false ∧ a 94 = false := by simpa [One, v85_245] using row135
      obtain ⟨v71_296, v94_297⟩ := pair_298
      have pair_300 : a 76 = false ∧ a 80 = false := by simpa [One, v95_283] using row136
      obtain ⟨v76_298, v80_299⟩ := pair_300
      have pair_302 : a 89 = false ∧ a 90 = false := by simpa [One, v68_250] using row137
      obtain ⟨v89_300, v90_301⟩ := pair_302
      have pair_304 : a 77 = false ∧ a 92 = false := by simpa [One, v83_275] using row139
      obtain ⟨v77_302, v92_303⟩ := pair_304
      have contradiction := row1
      simp [One, v3_261, v4_263, v5_231] at contradiction
    · have pair_306 : a 8 = false ∧ a 60 = false := by simpa [One, v50_230] using row47
      obtain ⟨v8_304, v60_305⟩ := pair_306
      have v58_306 : a 58 = true := by simpa [One, v8_304, v72_225] using row89
      have pair_309 : a 17 = false ∧ a 81 = false := by simpa [One, v58_306] using row104
      obtain ⟨v17_307, v81_308⟩ := pair_309
      have pair_311 : a 28 = false ∧ a 83 = false := by simpa [One, v50_230] using row106
      obtain ⟨v28_309, v83_310⟩ := pair_311
      have pair_313 : a 35 = false ∧ a 93 = false := by simpa [One, v58_306] using row119
      obtain ⟨v35_311, v93_312⟩ := pair_313
      have pair_315 : a 46 = false ∧ a 95 = false := by simpa [One, v50_230] using row121
      obtain ⟨v46_313, v95_314⟩ := pair_315
      have v102_315 : a 102 = true := by simpa [One, v60_305, v75_227] using row125
      have pair_318 : a 57 = false ∧ a 59 = false := by simpa [One, v58_306] using row19
      obtain ⟨v57_316, v59_317⟩ := pair_318
      have v82_318 : a 82 = true := by simpa [One, v81_308, v83_310] using row27
      have v94_319 : a 94 = true := by simpa [One, v93_312, v95_314] using row31
      have pair_322 : a 103 = false ∧ a 104 = false := by simpa [One, v102_315] using row34
      obtain ⟨v103_320, v104_321⟩ := pair_322
      have v24_322 : a 24 = true := by simpa [One, v0_0, v93_312] using row50
      have pair_325 : a 3 = false ∧ a 18 = false := by simpa [One, v94_319] using row51
      obtain ⟨v3_323, v18_324⟩ := pair_325
      have v42_325 : a 42 = true := by simpa [One, v1_1, v81_308] using row53
      have pair_328 : a 4 = false ∧ a 36 = false := by simpa [One, v82_318] using row54
      obtain ⟨v4_326, v36_327⟩ := pair_328
      have v67_328 : a 67 = true := by simpa [One, v17_307, v46_313] using row75
      have v68_329 : a 68 = true := by simpa [One, v28_309, v35_311] using row76
      have pair_332 : a 6 = false ∧ a 100 = false := by simpa [One, v24_322] using row81
      obtain ⟨v6_330, v100_331⟩ := pair_332
      have pair_334 : a 7 = false ∧ a 88 = false := by simpa [One, v42_325] using row84
      obtain ⟨v7_332, v88_333⟩ := pair_334
      have v5_334 : a 5 = true := by simpa [One, v57_316, v75_227] using row86
      have v11_335 : a 11 = true := by simpa [One, v59_317, v69_223] using row92
      have pair_338 : a 12 = false ∧ a 27 = false := by simpa [One, v102_315] using row95
      obtain ⟨v12_336, v27_337⟩ := pair_338
      have v15_338 : a 15 = false := by simpa [One, v24_322, v103_320] using row96
      have v21_339 : a 21 = true := by simpa [One, v18_324, v104_321] using row97
      have v16_340 : a 16 = true := by simpa [One, v51_224, v88_333] using row99
      have pair_343 : a 23 = false ∧ a 55 = false := by simpa [One, v82_318] using row105
      obtain ⟨v23_341, v55_342⟩ := pair_343
      have pair_345 : a 30 = false ∧ a 45 = false := by simpa [One, v102_315] using row110
      obtain ⟨v30_343, v45_344⟩ := pair_345
      have v33_345 : a 33 = false := by simpa [One, v42_325, v103_320] using row111
      have v39_346 : a 39 = true := by simpa [One, v36_327, v104_321] using row112
      have v34_347 : a 34 = true := by simpa [One, v51_224, v100_331] using row114
      have v41_348 : a 41 = false := by simpa [One, v55_342, v94_319] using row120
      have v63_349 : a 63 = true := by simpa [One, v72_225, v103_320] using row126
      have v66_350 : a 66 = true := by simpa [One, v69_223, v104_321] using row127
      have v64_351 : a 64 = true := by simpa [One, v81_308, v100_331] using row129
      have pair_354 : a 78 = false ∧ a 101 = false := by simpa [One, v67_328] using row130
      obtain ⟨v78_352, v101_353⟩ := pair_354
      have pair_356 : a 70 = false ∧ a 97 = false := by simpa [One, v82_318] using row132
      obtain ⟨v70_354, v97_355⟩ := pair_356
      have v65_356 : a 65 = true := by simpa [One, v88_333, v93_312] using row134
      have pair_359 : a 71 = false ∧ a 85 = false := by simpa [One, v94_319] using row135
      obtain ⟨v71_357, v85_358⟩ := pair_359
      have pair_361 : a 89 = false ∧ a 90 = false := by simpa [One, v68_329] using row137
      obtain ⟨v89_359, v90_360⟩ := pair_361
      have contradiction := row2
      simp [One, v6_330, v7_332, v8_304] at contradiction


private theorem One_of_sum (x y z : Bool)
    (h : weight x + weight y + weight z = 1) : One x y z := by
  unfold One
  cases x <;> cases y <;> cases z <;> simp [weight] at h ⊢

private theorem Lower (a : Fin 105 → Bool)
    (m : ∀ q : Fin 105, 1 ≤ ∑ j : Fin 3, weight (a (matching q j)))
    (f : ∀ q : Fin 35, (∑ j : Fin 3, weight (a (four q j))) ≤ 1) :
    (∀ q : Fin 105, (∑ j : Fin 3, weight (a (matching q j))) = 1) ∧
      (∀ q : Fin 35, (∑ j : Fin 3, weight (a (four q j))) = 1) := by
  have count :
      (∑ q : Fin 105, ∑ j : Fin 3, weight (a (matching q j))) =
      3 * (∑ q : Fin 35, ∑ j : Fin 3, weight (a (four q j))) := by
    calc
      _ = ∑ p : Fin 105 × Fin 3, weight (a (matching p.1 p.2)) :=
        (Fintype.sum_prod_type ..).symm
      _ = ∑ p : Fin 35 × Fin 3 × Fin 3, weight (a (four p.1 p.2.1)) := by
        rw [← matchingEquiv.sum_comp]
        apply Finset.sum_congr rfl
        intro p _
        change weight (a (matching p.1 p.2)) =
          weight (a (four (split (matching p.1 p.2)).1 (split (matching p.1 p.2)).2))
        rw [four_split]
      _ = _ := by
        rw [Fintype.sum_prod_type]
        simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Finset.mul_sum, Nat.cast_id]
  have lo : 105 ≤ ∑ q : Fin 105, ∑ j : Fin 3, weight (a (matching q j)) := by
    simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 105))) (fun q _ => m q)
  have hi : (∑ q : Fin 35, ∑ j : Fin 3, weight (a (four q j))) ≤ 35 := by
    simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 35))) (fun q _ => f q)
  have eqm : (∑ q : Fin 105, ∑ j : Fin 3, weight (a (matching q j))) = 105 := by omega
  have eqf : (∑ q : Fin 35, ∑ j : Fin 3, weight (a (four q j))) = 35 := by omega
  refine ⟨?_, ?_⟩
  · have equal : ∑ q : Fin 105, (1 : ℕ) =
        ∑ q : Fin 105, ∑ j : Fin 3, weight (a (matching q j)) := by simp [eqm]
    have := (Finset.sum_eq_sum_iff_of_le (fun q (_ : q ∈ Finset.univ) => m q)).mp equal
    exact fun q => (this q (mem_univ _)).symm
  · have equal : (∑ q : Fin 35, ∑ j : Fin 3, weight (a (four q j))) =
        ∑ q : Fin 35, (1 : ℕ) := by simp [eqf]
    have := (Finset.sum_eq_sum_iff_of_le (fun q (_ : q ∈ Finset.univ) => f q)).mp equal
    exact fun q => this q (mem_univ _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem firstRows : ∀ (q : Fin 35) (j : Fin 3), rows ⟨q.val, by omega⟩ j = four q j := by
  intro q
  fin_cases q <;> decide +kernel

private def family (q : Fin 35) : Finset (Fin 21) :=
  Finset.univ.filter (fun i => supports i ⊆ fourSets q)

private def witness (q : Fin 35) (k : Fin 3) : Finset (Fin 21) :=
  (family q).erase (pairs (four q k)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem witness_card : ∀ (q : Fin 35) (k : Fin 3), (witness q k).card = 5 ∧
    (fourSets q).card = 4 := by
  intro q
  fin_cases q <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem witness_edges : ∀ (q : Fin 35) (k : Fin 3),
    ∀ i j : witness q k, i.1 < j.1 → Disjoint (supports i) (supports j) →
      ∃ t : Fin 3, t ≠ k ∧ pairs (four q t) = (i.1, j.1) := by
  intro q
  fin_cases q <;> decide +kernel

private theorem four_le_one (H : SimpleGraph (Fin 21)) [DecidableRel H.Adj]
    (dis : ∀ i j, H.Adj i j → Disjoint (supports i) (supports j))
    (hall : ∀ I : Finset (Fin 21), Hᶜ.IsClique I → I.card ≤ (I.biUnion supports).card)
    (q : Fin 35) :
    (∑ j : Fin 3, weight (decide (¬ H.Adj (pairs (four q j)).1 (pairs (four q j)).2))) ≤ 1 := by
  let absent : Fin 3 → Bool := fun j => decide (¬ H.Adj (pairs (four q j)).1 (pairs (four q j)).2)
  change (∑ j : Fin 3, weight (absent j)) ≤ 1
  have someEdge (k : Fin 3) : ∃ t : Fin 3, t ≠ k ∧ absent t = false := by
    by_contra missing
    have no_edge (i j : Fin 21) (hi : i ∈ witness q k) (hj : j ∈ witness q k)
        (hlt : i < j) : ¬ H.Adj i j := by
      intro edge
      obtain ⟨t, htk, hp⟩ := witness_edges q k ⟨i, hi⟩ ⟨j, hj⟩ hlt (dis i j edge)
      apply missing
      refine ⟨t, htk, ?_⟩
      have he : H.Adj (pairs (four q t)).1 (pairs (four q t)).2 := by
        rw [hp]
        exact edge
      simp [absent, he]
    have independent : Hᶜ.IsClique (witness q k) := by
      intro i hi j hj hne
      exact ⟨hne, (lt_or_gt_of_ne hne).elim (no_edge i j hi hj)
        (fun hlt edge => no_edge j i hj hi hlt edge.symm)⟩
    have unionSub : (witness q k).biUnion supports ⊆ fourSets q := by
      intro y hy
      obtain ⟨i, hi, hy⟩ := Finset.mem_biUnion.mp hy
      exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).2 hy
    have c := hall _ independent
    have c' := Finset.card_le_card unionSub
    obtain ⟨h5, h4⟩ := witness_card q k
    omega
  generalize h0 : absent 0 = a0
  generalize h1 : absent 1 = a1
  generalize h2 : absent 2 = a2
  rw [Fin.sum_univ_three, h0, h1, h2]
  have prop : ∀ k : Fin 3, ∃ t : Fin 3, t ≠ k ∧ (![a0, a1, a2] : Fin 3 → Bool) t = false := by
    intro k
    obtain ⟨t, htk, hfalse⟩ := someEdge k
    refine ⟨t, htk, ?_⟩
    fin_cases t <;> simpa [← h0, ← h1, ← h2] using hfalse
  exact (show ∀ x y z : Bool,
      (∀ k : Fin 3, ∃ t : Fin 3, t ≠ k ∧ (![x,y,z] : Fin 3 → Bool) t = false) →
       weight x + weight y + weight z ≤ 1 by decide +kernel) _ _ _ prop

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem matching_edges : ∀ q : Fin 105,
    let (i, j, k) := matchingVertices q
    i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      (pairs (matching q 0) = (i, j) ∨ pairs (matching q 0) = (i, k) ∨
        pairs (matching q 0) = (j, k)) ∧
      (∃ t : Fin 3, pairs (matching q t) = (i, j)) ∧
      (∃ t : Fin 3, pairs (matching q t) = (i, k)) ∧
      (∃ t : Fin 3, pairs (matching q t) = (j, k)) := by
  intro q
  fin_cases q <;> decide +kernel

private theorem no_triangle (H : SimpleGraph (Fin 21)) (tri : H.CliqueFree 3)
    {i j k : Fin 21} (eij : H.Adj i j) (eik : H.Adj i k) (ejk : H.Adj j k) : False := by
  apply tri {i, j, k}
  refine ⟨?_, by simp [eij.ne, eik.ne, ejk.ne]⟩
  intro u hu v hv huv
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  all_goals first | exact eij | exact eik | exact ejk | exact eij.symm | exact eik.symm |
    exact ejk.symm | exact (huv rfl).elim

private theorem matching_ge_one (H : SimpleGraph (Fin 21)) [DecidableRel H.Adj]
    (tri : H.CliqueFree 3) (q : Fin 105) :
    1 ≤ ∑ j : Fin 3, weight (decide (¬ H.Adj (pairs (matching q j)).1 (pairs (matching q j)).2)) := by
  by_contra! tooFew
  have allEdges (t : Fin 3) : H.Adj (pairs (matching q t)).1 (pairs (matching q t)).2 := by
    by_contra absent
    have one : weight (decide (¬ H.Adj (pairs (matching q t)).1 (pairs (matching q t)).2)) = 1 := by
      simp [weight, absent]
    have b := Finset.single_le_sum
      (f := fun j : Fin 3 => weight (decide (¬ H.Adj (pairs (matching q j)).1 (pairs (matching q j)).2)))
      (fun i _ => Nat.zero_le _) (Finset.mem_univ t)
    omega
  have castEdge (t : Fin 3) {x y : Fin 21} (hp : pairs (matching q t) = (x, y)) : H.Adj x y := by
    have e := allEdges t
    rw [hp] at e
    exact e
  have table := matching_edges q
  dsimp only at table
  obtain ⟨_, _, _, _, ⟨t0, h0⟩, ⟨t1, h1⟩, ⟨t2, h2⟩⟩ := table
  exact no_triangle H tri (castEdge t0 h0) (castEdge t1 h1) (castEdge t2 h2)

theorem normalized_impossible (H : SimpleGraph (Fin 21)) (tri : H.CliqueFree 3)
    (dis : ∀ i j, H.Adj i j → Disjoint (supports i) (supports j))
    (hall : ∀ I : Finset (Fin 21), Hᶜ.IsClique I → I.card ≤ (I.biUnion supports).card) : False := by
  classical
  let a : Fin 105 → Bool := fun e => decide (¬ H.Adj (pairs e).1 (pairs e).2)
  obtain ⟨hm, hf⟩ := Lower a (matching_ge_one H tri) (four_le_one H dis hall)
  apply impossible a
  intro i
  apply One_of_sum
  by_cases hi : i.val < 35
  · let q : Fin 35 := ⟨i.val, hi⟩
    have hrow (j : Fin 3) : rows i j = four q j := firstRows q j
    simp only [hrow]
    simpa only [Fin.sum_univ_three] using hf q
  · let q : Fin 105 := ⟨i.val - 35, by omega⟩
    have heq : (⟨35 + q.val, by omega⟩ : Fin 140) = i := by
      apply Fin.ext
      change 35 + (i.val - 35) = i.val
      omega
    simpa only [matching, heq, Fin.sum_univ_three] using hm q

end OMA.Ramsey38.Uniform



open Finset SimpleGraph

namespace UniformSupports

private def triples : Finset (Finset (Fin 7)) :=
  (univ : Finset (Fin 7)).powersetCard 3

-- Weight triples meeting a fixed pair in zero, one, or two points by 2, 0, 6.
private def weight (p t : Finset (Fin 7)) : ℕ :=
  if p ⊆ t then 6 else if Disjoint p t then 2 else 0

set_option maxRecDepth 10000 in
private theorem weight_total :
    ∀ p : Finset (Fin 7), p.card = 2 → ∑ t ∈ triples, weight p t = 50 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem weight_pair :
    ∀ p q : Finset (Fin 7), p.card = 2 → q.card = 2 →
      ∑ t ∈ triples, (if q ⊆ t then weight p t else 0) = (if p = q then 30 else 6) := by
  decide +kernel

/-- A Hall inequality on independent sets forces 21 two-point supports on seven points
to be distinct. For each chosen pair the weighted triple count isolates its multiplicity. -/
theorem pair_injective
    (G : SimpleGraph (Fin 21)) (P : Fin 21 → Finset (Fin 7))
    (numPairs : 18 ≤ (univ.filter (fun i : Fin 21 => (P i).card = 2)).card)
    (apart : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    (hall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card) :
    Set.InjOn P {i | (P i).card = 2} := by
  classical
  let pairs := univ.filter (fun i : Fin 21 => (P i).card = 2)
  let inside (t : Finset (Fin 7)) := pairs.filter (fun i => P i ⊆ t)
  have cap (t : Finset (Fin 7)) (ht : t ∈ triples) : (inside t).card ≤ 3 := by
    have ht3 : t.card = 3 := (mem_powersetCard.mp ht).2
    have clique : Gᶜ.IsClique (inside t) := by
      intro i hi j hj ne
      refine ⟨ne, fun adj => ?_⟩
      have hsubset : P i ∪ P j ⊆ t :=
        union_subset (mem_filter.mp hi).2 (mem_filter.mp hj).2
      have count := card_le_card hsubset
      have si : (P i).card = 2 := (mem_filter.mp (mem_filter.mp hi).1).2
      have sj : (P j).card = 2 := (mem_filter.mp (mem_filter.mp hj).1).2
      rw [card_union_of_disjoint (apart i j adj), si, sj, ht3] at count
      omega
    have cover : (inside t).biUnion P ⊆ t := by
      intro x hx
      obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp hi).2 hxi
    exact (hall _ clique).trans (ht3 ▸ card_le_card cover)
  intro i sizeI j _ same
  change (P i).card = 2 at sizeI
  by_contra ne
  let p := P i
  let copies := univ.filter (fun k : Fin 21 => P k = p)
  have two : 2 ≤ copies.card := by
    have sub : {i, j} ⊆ copies := by
      intro k hk
      simp only [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _, rfl⟩
      · exact mem_filter.mpr ⟨mem_univ _, same.symm⟩
    simpa [ne] using card_le_card sub
  have bound : ∑ t ∈ triples, (inside t).card * weight p t ≤ 150 := by
    calc
      _ ≤ ∑ t ∈ triples, 3 * weight p t :=
        sum_le_sum fun t ht => Nat.mul_le_mul_right _ (cap t ht)
      _ = 150 := by rw [← Finset.mul_sum, weight_total p sizeI]
                    decide
  have count : ∑ t ∈ triples, (inside t).card * weight p t = 6 * pairs.card + 24 * copies.card := by
    calc
      _ = ∑ t ∈ triples, ∑ k ∈ pairs, if P k ⊆ t then weight p t else 0 := by
        apply sum_congr rfl
        intro t _
        rw [← sum_filter]
        simp [inside]
      _ = ∑ k ∈ pairs, ∑ t ∈ triples, if P k ⊆ t then weight p t else 0 :=
        sum_comm
      _ = ∑ k ∈ pairs, (6 + if P k = p then 24 else 0) := by
        apply sum_congr rfl
        intro k hk
        rw [weight_pair p (P k) sizeI (mem_filter.mp hk).2]
        by_cases h : P k = p
        · simp [h]
        · have hr : p ≠ P k := Ne.symm h
          simp [h, hr]
      _ = 6 * pairs.card + 24 * copies.card := by
        have hf : pairs.filter (fun k => P k = p) = copies := by
          ext k
          simp only [pairs, copies, mem_filter, mem_univ, true_and]
          exact and_iff_right_of_imp (fun eq => eq.symm ▸ (show p.card = 2 from sizeI))
        rw [sum_add_distrib, ← sum_filter]
        simp [hf, Nat.mul_comm]
  change 18 ≤ pairs.card at numPairs
  omega

theorem injective
    (G : SimpleGraph (Fin 21)) (P : Fin 21 → Finset (Fin 7))
    (size : ∀ i, (P i).card = 2)
    (apart : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    (hall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card) :
    Function.Injective P := by
  have count : 18 ≤ (univ.filter (fun i : Fin 21 => (P i).card = 2)).card := by simp [size]
  exact fun i j eq => pair_injective G P count apart hall (size i) (size j) eq

private theorem set_card : Fintype.card {p : Finset (Fin 7) // p.card = 2} = 21 := by
  decide +kernel

/-- Transport the uniformly supported case to any fixed enumeration of all pairs. -/
theorem relabel
    (U : Fin 21 → Finset (Fin 7)) (u_size : ∀ i, (U i).card = 2)
    (u_inj : Function.Injective U)
    (impossible : ∀ (G : SimpleGraph (Fin 21)), G.CliqueFree 3 →
      (∀ i j, G.Adj i j → Disjoint (U i) (U j)) →
      (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion U).card) → False)
    (G : SimpleGraph (Fin 21)) (P : Fin 21 → Finset (Fin 7))
    (tri : G.CliqueFree 3) (p_size : ∀ i, (P i).card = 2)
    (apart : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    (hall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card) : False := by
  classical
  let toEquiv (Q : Fin 21 → Finset (Fin 7)) (sz : ∀ i, (Q i).card = 2)
      (inj : Function.Injective Q) : Fin 21 ≃ {p : Finset (Fin 7) // p.card = 2} :=
    Equiv.ofBijective (fun i => ⟨Q i, sz i⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun _ _ eq => inj (congrArg Subtype.val eq), by rw [Fintype.card_fin, set_card]⟩)
  let e := (toEquiv U u_size u_inj).trans
    (toEquiv P p_size (injective G P p_size apart hall)).symm
  have agrees (i : Fin 21) : P (e i) = U i := by
    exact congrArg Subtype.val
      ((toEquiv P p_size (injective G P p_size apart hall)).apply_symm_apply
        (toEquiv U u_size u_inj i))
  apply impossible (G.comap e) (CliqueFree.comap (SimpleGraph.Embedding.comap e.toEmbedding G).isContained tri)
  · intro i j adj
    simpa only [agrees] using apart (e i) (e j) adj
  · intro I free
    have independent : Gᶜ.IsClique (I.map e.toEmbedding) := by
      intro x hx y hy ne
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
      exact ⟨ne, (free hi hj (fun eq => ne (congrArg e eq))).2⟩
    have covered : (I.map e.toEmbedding).biUnion P = I.biUnion U := by
      ext a
      simp only [mem_biUnion, mem_map]
      constructor
      · rintro ⟨_, ⟨i, hi, rfl⟩, ha⟩
        exact ⟨i, hi, agrees i ▸ ha⟩
      · rintro ⟨i, hi, ha⟩
        exact ⟨e i, ⟨i, hi, rfl⟩, (agrees i).symm ▸ ha⟩
    simpa only [card_map, covered] using hall _ independent

end UniformSupports


theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H2_R1.H1 := by
  intro G P tri sizes apart hall
  exact UniformSupports.relabel OMA.Ramsey38.Uniform.supports (by decide +kernel)
    (by decide +kernel) OMA.Ramsey38.Uniform.normalized_impossible
    G P tri sizes apart hall
