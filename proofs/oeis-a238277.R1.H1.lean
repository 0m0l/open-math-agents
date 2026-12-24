import OMAReductions.R_oeis_a238277_R1

-- Step oeis-a238277.R1.H1: hypothesis H1 of reduction oeis-a238277.R1
-- Credit: @ToshikiShimizu
-- 方針: 各 n (0 < n ≤ 500) に k < n と s を表 W で与え、区間 (k n, (k + 1) n] の素数の個数が s * s であることを
-- カーネル計算 (decide +kernel) で確認する。素数判定は試し割りの Bool 関数 isP で、Nat.Prime と同値であることを証明する。

namespace OMA.A238277H1

open OMA.S_oeis_a238277

/-- 試し割り: d, d+1, ... で d * d ≤ m の範囲に m の約数がなければ true。fuel は再帰の燃料。 -/
def noDiv (m : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d => if m < d * d then true else if m % d = 0 then false else noDiv m fuel (d + 1)

/-- 計算可能な素数判定 (試し割り)。 -/
def isP (m : ℕ) : Bool := decide (2 ≤ m) && noDiv m m 2

theorem noDiv_sound {m : ℕ} (fuel : ℕ) : ∀ d, noDiv m fuel d = true →
    ∀ k, d ≤ k → k < d + fuel → k * k ≤ m → ¬ k ∣ m := by
  induction fuel with
  | zero => intro d _ k h1 h2; omega
  | succ f ih =>
    intro d h k hdk hk hkk hdiv
    simp only [noDiv] at h
    split_ifs at h with h1 h2
    · have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · rcases Nat.eq_or_lt_of_le hdk with rfl | hlt
      · exact h2 (Nat.mod_eq_zero_of_dvd hdiv)
      · exact ih (d + 1) h k (by omega) (by omega) hkk hdiv

theorem noDiv_complete {m : ℕ} (hm : m.Prime) (fuel : ℕ) : ∀ d, 2 ≤ d → noDiv m fuel d = true := by
  induction fuel with
  | zero => intro d _; rfl
  | succ f ih =>
    intro d hd
    simp only [noDiv]
    split_ifs with h1 h2
    · rfl
    · exfalso
      rcases hm.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h2) with h | h
      · omega
      · have : m * 2 ≤ m * d := Nat.mul_le_mul_left m hd
        rw [h] at h1 this
        omega
    · exact ih (d + 1) (by omega)

theorem isP_iff (m : ℕ) : isP m = true ↔ m.Prime := by
  constructor
  · intro h
    simp only [isP, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h2, h⟩ := h
    by_contra hp
    have hmf := Nat.minFac_prime (show m ≠ 1 by omega)
    have hle : m.minFac * m.minFac ≤ m := by
      have := Nat.minFac_sq_le_self (by omega : 0 < m) hp
      simpa [sq] using this
    have hm' : m.minFac ≤ m := Nat.minFac_le (by omega)
    exact noDiv_sound m 2 h m.minFac hmf.two_le (by omega) hle (Nat.minFac_dvd m)
  · intro h
    simp only [isP, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h.two_le, noDiv_complete h m 2 le_rfl⟩

/-- 区間 (lo, lo + l] の素数の個数 (計算可能版)。 -/
def cnt (lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | l + 1 => cnt lo l + (if isP (lo + l + 1) then 1 else 0)

theorem cnt_eq (lo l : ℕ) : ((Finset.Ioc lo (lo + l)).filter Nat.Prime).card = cnt lo l := by
  induction l with
  | zero => simp [cnt]
  | succ l ih =>
    rw [Finset.card_filter] at ih ⊢
    rw [show lo + (l + 1) = (lo + l) + 1 by omega, Finset.sum_Ioc_succ_top (by omega), ih, cnt]
    by_cases h : (lo + l + 1).Prime
    · simp [h, (isP_iff _).2 h]
    · have h' : isP (lo + l + 1) = false := by
        cases hb : isP (lo + l + 1)
        · rfl
        · exact absurd ((isP_iff _).1 hb) h
      simp [h, h']

theorem primesIn_eq (n k : ℕ) : primesIn n k = cnt (k * n) n := by
  unfold primesIn
  rw [show (k + 1) * n = k * n + n by ring]
  exact cnt_eq _ _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- 表の第 0 ブロック。 -/
def W0 : List (ℕ × ℕ × ℕ) := [
  (1, 0, 0),
  (2, 0, 1),
  (3, 1, 1),
  (4, 2, 1),
  (5, 1, 1),
  (6, 4, 1),
  (7, 0, 2),
  (8, 0, 2),
  (9, 0, 2),
  (10, 0, 2),
  (11, 9, 2),
  (12, 1, 2),
  (13, 9, 1),
  (14, 2, 2),
  (15, 1, 2),
  (16, 2, 2),
  (17, 1, 2),
  (18, 1, 2),
  (19, 1, 2),
  (20, 1, 2),
  (21, 4, 2),
  (22, 2, 2),
  (23, 0, 3),
  (24, 0, 3),
  (25, 0, 3),
  (26, 0, 3),
  (27, 0, 3),
  (28, 0, 3),
  (29, 4, 2),
  (30, 10, 2),
  (31, 9, 2),
  (32, 10, 2),
  (33, 9, 2),
  (34, 8, 2),
  (35, 19, 2),
  (36, 1, 3),
  (37, 1, 3),
  (38, 1, 3),
  (39, 1, 3),
  (40, 4, 3),
  (41, 1, 3),
  (42, 3, 3),
  (43, 1, 3),
  (44, 1, 3),
  (45, 3, 3),
  (46, 2, 3),
  (47, 1, 3),
  (48, 1, 3),
  (49, 2, 3),
  (50, 5, 3)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- 表の第 1 ブロック。 -/
def W1 : List (ℕ × ℕ × ℕ) := [
  (51, 6, 3),
  (52, 2, 3),
  (53, 0, 4),
  (54, 0, 4),
  (55, 0, 4),
  (56, 0, 4),
  (57, 0, 4),
  (58, 0, 4),
  (59, 5, 3),
  (60, 6, 3),
  (61, 4, 3),
  (62, 10, 3),
  (63, 5, 3),
  (64, 11, 3),
  (65, 8, 3),
  (66, 8, 3),
  (67, 10, 3),
  (68, 7, 3),
  (69, 7, 3),
  (70, 7, 3),
  (71, 7, 3),
  (72, 7, 3),
  (73, 7, 3),
  (74, 24, 3),
  (75, 16, 3),
  (76, 15, 3),
  (77, 21, 3),
  (78, 6, 3),
  (79, 14, 3),
  (80, 14, 3),
  (81, 2, 4),
  (82, 1, 4),
  (83, 32, 4),
  (84, 1, 4),
  (85, 1, 4),
  (86, 1, 4),
  (87, 25, 3),
  (88, 2, 4),
  (89, 1, 4),
  (90, 2, 4),
  (91, 2, 4),
  (92, 2, 4),
  (93, 6, 4),
  (94, 6, 4),
  (95, 4, 4),
  (96, 4, 4),
  (97, 0, 5),
  (98, 0, 5),
  (99, 0, 5),
  (100, 0, 5)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- 表の第 2 ブロック。 -/
def W2 : List (ℕ × ℕ × ℕ) := [
  (101, 2, 4),
  (102, 2, 4),
  (103, 5, 4),
  (104, 3, 4),
  (105, 3, 4),
  (106, 3, 4),
  (107, 3, 4),
  (108, 4, 4),
  (109, 4, 4),
  (110, 4, 4),
  (111, 6, 4),
  (112, 4, 4),
  (113, 4, 4),
  (114, 8, 4),
  (115, 10, 4),
  (116, 4, 4),
  (117, 10, 4),
  (118, 4, 4),
  (119, 7, 4),
  (120, 7, 4),
  (121, 9, 4),
  (122, 13, 4),
  (123, 9, 4),
  (124, 13, 4),
  (125, 9, 4),
  (126, 7, 4),
  (127, 7, 4),
  (128, 15, 4),
  (129, 13, 4),
  (130, 14, 4),
  (131, 13, 4),
  (132, 13, 4),
  (133, 16, 4),
  (134, 10, 4),
  (135, 1, 5),
  (136, 12, 4),
  (137, 1, 5),
  (138, 1, 5),
  (139, 1, 5),
  (140, 1, 5),
  (141, 13, 4),
  (142, 12, 4),
  (143, 12, 4),
  (144, 26, 4),
  (145, 9, 4),
  (146, 20, 4),
  (147, 9, 4),
  (148, 9, 4),
  (149, 16, 4),
  (150, 2, 5)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- 表の第 3 ブロック。 -/
def W3 : List (ℕ × ℕ × ℕ) := [
  (151, 0, 6),
  (152, 0, 6),
  (153, 0, 6),
  (154, 0, 6),
  (155, 0, 6),
  (156, 0, 6),
  (157, 20, 4),
  (158, 37, 4),
  (159, 2, 5),
  (160, 6, 5),
  (161, 3, 5),
  (162, 6, 5),
  (163, 3, 5),
  (164, 3, 5),
  (165, 6, 5),
  (166, 12, 5),
  (167, 7, 5),
  (168, 3, 5),
  (169, 28, 4),
  (170, 5, 5),
  (171, 5, 5),
  (172, 4, 5),
  (173, 4, 5),
  (174, 4, 5),
  (175, 4, 5),
  (176, 4, 5),
  (177, 5, 5),
  (178, 5, 5),
  (179, 33, 4),
  (180, 6, 5),
  (181, 6, 5),
  (182, 35, 4),
  (183, 7, 5),
  (184, 7, 5),
  (185, 10, 5),
  (186, 19, 5),
  (187, 8, 5),
  (188, 7, 5),
  (189, 61, 4),
  (190, 26, 5),
  (191, 9, 5),
  (192, 7, 5),
  (193, 11, 5),
  (194, 6, 5),
  (195, 20, 5),
  (196, 16, 5),
  (197, 12, 5),
  (198, 8, 5),
  (199, 6, 5),
  (200, 9, 5)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- 表の第 4 ブロック。 -/
def W4 : List (ℕ × ℕ × ℕ) := [
  (201, 6, 5),
  (202, 8, 5),
  (203, 16, 5),
  (204, 6, 5),
  (205, 16, 5),
  (206, 10, 5),
  (207, 8, 5),
  (208, 8, 5),
  (209, 19, 5),
  (210, 11, 5),
  (211, 13, 5),
  (212, 10, 5),
  (213, 18, 5),
  (214, 13, 5),
  (215, 13, 5),
  (216, 1, 6),
  (217, 13, 5),
  (218, 19, 5),
  (219, 8, 5),
  (220, 8, 5),
  (221, 2, 6),
  (222, 13, 5),
  (223, 26, 5),
  (224, 26, 5),
  (225, 47, 5),
  (226, 2, 6),
  (227, 0, 7),
  (228, 0, 7),
  (229, 2, 6),
  (230, 2, 6),
  (231, 2, 6),
  (232, 6, 6),
  (233, 27, 5),
  (234, 25, 5),
  (235, 6, 6),
  (236, 6, 6),
  (237, 2, 6),
  (238, 2, 6),
  (239, 2, 6),
  (240, 2, 6),
  (241, 2, 6),
  (242, 2, 6),
  (243, 12, 5),
  (244, 2, 6),
  (245, 19, 5),
  (246, 2, 6),
  (247, 4, 6),
  (248, 4, 6),
  (249, 4, 6),
  (250, 3, 6)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- 表の第 5 ブロック。 -/
def W5 : List (ℕ × ℕ × ℕ) := [
  (251, 4, 6),
  (252, 28, 5),
  (253, 4, 6),
  (254, 5, 6),
  (255, 3, 6),
  (256, 6, 6),
  (257, 3, 6),
  (258, 3, 6),
  (259, 4, 6),
  (260, 4, 6),
  (261, 27, 5),
  (262, 51, 5),
  (263, 57, 5),
  (264, 27, 5),
  (265, 7, 6),
  (266, 13, 6),
  (267, 7, 6),
  (268, 5, 6),
  (269, 19, 5),
  (270, 60, 5),
  (271, 7, 6),
  (272, 4, 6),
  (273, 4, 6),
  (274, 4, 6),
  (275, 4, 6),
  (276, 59, 5),
  (277, 4, 6),
  (278, 7, 6),
  (279, 66, 5),
  (280, 7, 6),
  (281, 13, 6),
  (282, 57, 5),
  (283, 7, 6),
  (284, 12, 6),
  (285, 19, 6),
  (286, 6, 6),
  (287, 6, 6),
  (288, 6, 6),
  (289, 6, 6),
  (290, 7, 6),
  (291, 7, 6),
  (292, 7, 6),
  (293, 6, 6),
  (294, 6, 6),
  (295, 13, 6),
  (296, 8, 6),
  (297, 8, 6),
  (298, 12, 6),
  (299, 8, 6),
  (300, 8, 6)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- 表の第 6 ブロック。 -/
def W6 : List (ℕ × ℕ × ℕ) := [
  (301, 14, 6),
  (302, 39, 6),
  (303, 10, 6),
  (304, 1, 7),
  (305, 1, 7),
  (306, 1, 7),
  (307, 1, 7),
  (308, 1, 7),
  (309, 10, 6),
  (310, 13, 6),
  (311, 0, 8),
  (312, 0, 8),
  (313, 1, 7),
  (314, 1, 7),
  (315, 1, 7),
  (316, 22, 6),
  (317, 1, 7),
  (318, 1, 7),
  (319, 1, 7),
  (320, 1, 7),
  (321, 9, 6),
  (322, 9, 6),
  (323, 14, 6),
  (324, 9, 6),
  (325, 18, 6),
  (326, 14, 6),
  (327, 3, 7),
  (328, 13, 6),
  (329, 9, 6),
  (330, 3, 7),
  (331, 3, 7),
  (332, 19, 6),
  (333, 3, 7),
  (334, 3, 7),
  (335, 3, 7),
  (336, 3, 7),
  (337, 29, 6),
  (338, 15, 6),
  (339, 19, 6),
  (340, 4, 7),
  (341, 2, 7),
  (342, 21, 6),
  (343, 24, 6),
  (344, 2, 7),
  (345, 4, 7),
  (346, 2, 7),
  (347, 4, 7),
  (348, 4, 7),
  (349, 20, 6),
  (350, 20, 6)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- 表の第 7 ブロック。 -/
def W7 : List (ℕ × ℕ × ℕ) := [
  (351, 32, 6),
  (352, 22, 6),
  (353, 22, 6),
  (354, 28, 6),
  (355, 18, 6),
  (356, 29, 6),
  (357, 47, 6),
  (358, 14, 6),
  (359, 31, 6),
  (360, 7, 7),
  (361, 7, 7),
  (362, 3, 7),
  (363, 3, 7),
  (364, 3, 7),
  (365, 3, 7),
  (366, 4, 7),
  (367, 21, 6),
  (368, 4, 7),
  (369, 4, 7),
  (370, 36, 6),
  (371, 3, 7),
  (372, 31, 6),
  (373, 19, 6),
  (374, 5, 7),
  (375, 7, 7),
  (376, 44, 6),
  (377, 30, 6),
  (378, 30, 6),
  (379, 30, 6),
  (380, 35, 6),
  (381, 9, 7),
  (382, 37, 6),
  (383, 5, 7),
  (384, 5, 7),
  (385, 6, 7),
  (386, 6, 7),
  (387, 5, 7),
  (388, 5, 7),
  (389, 29, 6),
  (390, 18, 6),
  (391, 9, 7),
  (392, 14, 7),
  (393, 4, 7),
  (394, 4, 7),
  (395, 4, 7),
  (396, 4, 7),
  (397, 4, 7),
  (398, 15, 7),
  (399, 74, 6),
  (400, 10, 7)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- 表の第 8 ブロック。 -/
def W8 : List (ℕ × ℕ × ℕ) := [
  (401, 9, 7),
  (402, 9, 7),
  (403, 51, 6),
  (404, 9, 7),
  (405, 13, 7),
  (406, 13, 7),
  (407, 9, 7),
  (408, 12, 7),
  (409, 12, 7),
  (410, 13, 7),
  (411, 9, 7),
  (412, 9, 7),
  (413, 16, 7),
  (414, 1, 8),
  (415, 9, 7),
  (416, 22, 7),
  (417, 13, 7),
  (418, 7, 7),
  (419, 0, 9),
  (420, 0, 9),
  (421, 1, 8),
  (422, 1, 8),
  (423, 1, 8),
  (424, 1, 8),
  (425, 1, 8),
  (426, 1, 8),
  (427, 10, 7),
  (428, 12, 7),
  (429, 7, 7),
  (430, 11, 7),
  (431, 7, 7),
  (432, 15, 7),
  (433, 27, 7),
  (434, 12, 7),
  (435, 14, 7),
  (436, 2, 8),
  (437, 2, 8),
  (438, 2, 8),
  (439, 9, 7),
  (440, 2, 8),
  (441, 2, 8),
  (442, 22, 7),
  (443, 2, 8),
  (444, 17, 7),
  (445, 14, 7),
  (446, 10, 7),
  (447, 10, 7),
  (448, 15, 7),
  (449, 15, 7),
  (450, 40, 7)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- 表の第 9 ブロック。 -/
def W9 : List (ℕ × ℕ × ℕ) := [
  (451, 16, 7),
  (452, 14, 7),
  (453, 21, 7),
  (454, 14, 7),
  (455, 18, 7),
  (456, 15, 7),
  (457, 21, 7),
  (458, 2, 8),
  (459, 2, 8),
  (460, 37, 7),
  (461, 2, 8),
  (462, 2, 8),
  (463, 2, 8),
  (464, 2, 8),
  (465, 32, 7),
  (466, 23, 7),
  (467, 2, 8),
  (468, 2, 8),
  (469, 17, 7),
  (470, 2, 8),
  (471, 31, 7),
  (472, 15, 7),
  (473, 21, 7),
  (474, 16, 7),
  (475, 16, 7),
  (476, 2, 8),
  (477, 2, 8),
  (478, 17, 7),
  (479, 36, 7),
  (480, 4, 8),
  (481, 4, 8),
  (482, 4, 8),
  (483, 4, 8),
  (484, 4, 8),
  (485, 3, 8),
  (486, 3, 8),
  (487, 27, 7),
  (488, 4, 8),
  (489, 11, 8),
  (490, 11, 8),
  (491, 3, 8),
  (492, 3, 8),
  (493, 3, 8),
  (494, 3, 8),
  (495, 3, 8),
  (496, 22, 7),
  (497, 35, 7),
  (498, 14, 7),
  (499, 14, 7),
  (500, 3, 8)]

/-- 各 n に対する (n, k, s) の表 (計算の負荷を分けるためブロックに分割)。 -/
def W : List (ℕ × ℕ × ℕ) :=
  W0 ++ W1 ++ W2 ++ W3 ++ W4 ++ W5 ++ W6 ++ W7 ++ W8 ++ W9

/-- 1 行の検査。 -/
def okE (e : ℕ × ℕ × ℕ) : Bool :=
  decide (e.2.1 < e.1) && decide (cnt (e.2.1 * e.1) e.1 = e.2.2 * e.2.2)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem W_fst : W.map Prod.fst = List.range' 1 500 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem W0_ok : W0.all okE = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem W1_ok : W1.all okE = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem W2_ok : W2.all okE = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem W3_ok : W3.all okE = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem W4_ok : W4.all okE = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem W5_ok : W5.all okE = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem W6_ok : W6.all okE = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem W7_ok : W7.all okE = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem W8_ok : W8.all okE = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem W9_ok : W9.all okE = true := by decide +kernel

theorem W_ok : W.all okE = true := by
  simp only [W, List.all_append, W0_ok, W1_ok, W2_ok, W3_ok, W4_ok, W5_ok, W6_ok, W7_ok, W8_ok, W9_ok, Bool.and_self]

end OMA.A238277H1

open OMA.S_oeis_a238277 OMA.A238277H1 in
theorem OMA.solution : OMA.R_oeis_a238277_R1.H1 := by
  intro n hn hle
  have hmem : n ∈ W.map Prod.fst := by
    rw [W_fst, List.mem_range']
    exact ⟨n - 1, by omega, by omega⟩
  obtain ⟨⟨m, k, s⟩, hw, hm⟩ := List.mem_map.1 hmem
  simp only at hm
  subst hm
  have hok : okE (m, k, s) = true := List.all_eq_true.1 W_ok _ hw
  simp only [okE, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨h1, h2⟩ := hok
  unfold a
  apply Finset.card_pos.2
  refine ⟨k, Finset.mem_filter.2 ⟨Finset.mem_range.2 h1, ?_⟩⟩
  rw [primesIn_eq, h2]
  exact ⟨s, rfl⟩
