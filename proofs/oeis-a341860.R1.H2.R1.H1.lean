import OMAReductions.R_oeis_a341860_R1_H2_R1

/-!
Prime sets for the Carmichael quotient.

The set S contains 2. At a prime r of S use exponent
v_r(n) + 1 + [r=2] in k. The r-part of λ(r^(2 v_r(k))) then
equals the r-part of nk. The other contributions, from r-1, all
divide nk. At primes outside S we require the needed power in
some r-1. Thus λ(k²) = nk. The conditions persist under unions
of sets for individual prime powers dividing n.

For m ≤ 1000 find q = jm+1 prime with j dividing 60060.
Adjoin q to the single set {2,3,5,7,11,13}. The trial primality
checker is from longvvy's merged A341860 R1.H1 proof.
-/

open ArithmeticFunction

private def trial (p bound : ℕ) : Bool :=
  decide (2 ≤ p ∧ p < (bound + 1) * (bound + 1)) &&
    (List.range' 2 (bound - 1)).all (fun d => decide (p % d ≠ 0))

private theorem trial_prime {p bound : ℕ} (h : trial p bound = true) : p.Prime := by
  simp only [trial, Bool.and_eq_true, decide_eq_true_eq] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1.1, fun d hd hdp divides => ?_⟩
  have hbound := Nat.sqrt_lt.mpr h.1.2
  have hmem : d ∈ List.range' 2 (bound - 1) := by
    rw [List.mem_range']
    exact ⟨d - 2, by omega, by omega⟩
  have hmod := List.all_eq_true.mp h.2 d hmem
  exact (of_decide_eq_true hmod) (Nat.mod_eq_zero_of_dvd divides)

private def checkRow (r : ℕ × ℕ × ℕ) : Bool :=
  decide (r.2.1 ∣ 60060) && trial (r.1*r.2.1+1) r.2.2

private def block0 : List (ℕ × ℕ × ℕ) := [
  (1, 1, 1), (2, 1, 1), (3, 2, 2), (4, 1, 2),
  (5, 2, 3), (6, 1, 2), (7, 4, 5), (8, 2, 4),
  (9, 2, 4), (10, 1, 3), (11, 2, 4), (12, 1, 3),
  (13, 4, 7), (14, 2, 5), (15, 2, 5), (16, 1, 4),
  (17, 6, 10), (18, 1, 4), (19, 10, 13), (20, 2, 6)]

private def block20 : List (ℕ × ℕ × ℕ) := [
  (21, 2, 6), (22, 1, 4), (23, 2, 6), (24, 3, 8),
  (25, 4, 10), (26, 2, 7), (27, 4, 10), (28, 1, 5),
  (29, 2, 7), (30, 1, 5), (31, 10, 17), (32, 3, 9),
  (33, 2, 8), (34, 3, 10), (35, 2, 8), (36, 1, 6),
  (37, 4, 12), (38, 5, 13), (39, 2, 8), (40, 1, 6)]

private def block40 : List (ℕ × ℕ × ℕ) := [
  (41, 2, 9), (42, 1, 6), (43, 4, 13), (44, 2, 9),
  (45, 4, 13), (46, 1, 6), (47, 6, 16), (48, 2, 9),
  (49, 4, 14), (50, 2, 10), (51, 2, 10), (52, 1, 7),
  (53, 2, 10), (54, 2, 10), (55, 6, 18), (56, 2, 10),
  (57, 4, 15), (58, 1, 7), (59, 12, 26), (60, 1, 7)]

private def block60 : List (ℕ × ℕ × ℕ) := [
  (61, 6, 19), (62, 5, 17), (63, 2, 11), (64, 3, 13),
  (65, 2, 11), (66, 1, 8), (67, 4, 16), (68, 2, 11),
  (69, 2, 11), (70, 1, 8), (71, 12, 29), (72, 1, 8),
  (73, 4, 17), (74, 2, 12), (75, 2, 12), (76, 3, 15),
  (77, 6, 21), (78, 1, 8), (79, 4, 17), (80, 3, 15)]

private def block80 : List (ℕ × ℕ × ℕ) := [
  (81, 2, 12), (82, 1, 9), (83, 2, 12), (84, 4, 18),
  (85, 12, 31), (86, 2, 13), (87, 4, 18), (88, 1, 9),
  (89, 2, 13), (90, 2, 13), (91, 6, 23), (92, 3, 16),
  (93, 4, 19), (94, 3, 16), (95, 2, 13), (96, 1, 9),
  (97, 4, 19), (98, 2, 14), (99, 2, 14), (100, 1, 10)]

private def block100 : List (ℕ × ℕ × ℕ) := [
  (101, 6, 24), (102, 1, 10), (103, 6, 24), (104, 3, 17),
  (105, 2, 14), (106, 1, 10), (107, 6, 25), (108, 1, 10),
  (109, 10, 33), (110, 3, 18), (111, 2, 14), (112, 1, 10),
  (113, 2, 15), (114, 2, 15), (115, 4, 21), (116, 2, 15),
  (117, 10, 34), (118, 6, 26), (119, 2, 15), (120, 2, 15)]

private def block120 : List (ℕ × ℕ × ℕ) := [
  (121, 6, 26), (122, 3, 19), (123, 6, 27), (124, 3, 19),
  (125, 2, 15), (126, 1, 11), (127, 4, 22), (128, 2, 16),
  (129, 10, 35), (130, 1, 11), (131, 2, 16), (132, 3, 19),
  (133, 12, 39), (134, 2, 16), (135, 2, 16), (136, 1, 11),
  (137, 6, 28), (138, 1, 11), (139, 4, 23), (140, 2, 16)]

private def block140 : List (ℕ × ℕ × ℕ) := [
  (141, 2, 16), (142, 4, 23), (143, 6, 29), (144, 3, 20),
  (145, 10, 38), (146, 2, 17), (147, 6, 29), (148, 1, 12),
  (149, 12, 42), (150, 1, 12), (151, 6, 30), (152, 3, 21),
  (153, 2, 17), (154, 3, 21), (155, 2, 17), (156, 1, 12),
  (157, 10, 39), (158, 2, 17), (159, 20, 56), (160, 4, 25)]

private def block160 : List (ℕ × ℕ × ℕ) := [
  (161, 6, 31), (162, 1, 12), (163, 4, 25), (164, 5, 28),
  (165, 2, 18), (166, 1, 12), (167, 14, 48), (168, 2, 18),
  (169, 4, 26), (170, 6, 31), (171, 12, 45), (172, 1, 13),
  (173, 2, 18), (174, 2, 18), (175, 4, 26), (176, 2, 18),
  (177, 4, 26), (178, 1, 13), (179, 2, 18), (180, 1, 13)]

private def block180 : List (ℕ × ℕ × ℕ) := [
  (181, 6, 32), (182, 3, 23), (183, 2, 19), (184, 7, 35),
  (185, 12, 47), (186, 2, 19), (187, 6, 33), (188, 5, 30),
  (189, 2, 19), (190, 1, 13), (191, 2, 19), (192, 1, 13),
  (193, 4, 27), (194, 2, 19), (195, 6, 34), (196, 1, 14),
  (197, 44, 93), (198, 1, 14), (199, 4, 28), (200, 2, 20)]

private def block200 : List (ℕ × ℕ × ℕ) := [
  (201, 10, 44), (202, 3, 24), (203, 12, 49), (204, 2, 20),
  (205, 4, 28), (206, 3, 24), (207, 4, 28), (208, 6, 35),
  (209, 2, 20), (210, 1, 14), (211, 10, 45), (212, 5, 32),
  (213, 4, 29), (214, 3, 25), (215, 2, 20), (216, 2, 20),
  (217, 6, 36), (218, 5, 33), (219, 2, 20), (220, 3, 25)]

private def block220 : List (ℕ × ℕ × ℕ) := [
  (221, 2, 21), (222, 1, 14), (223, 12, 51), (224, 2, 21),
  (225, 10, 47), (226, 1, 15), (227, 26, 76), (228, 1, 15),
  (229, 12, 52), (230, 2, 21), (231, 2, 21), (232, 1, 15),
  (233, 2, 21), (234, 4, 30), (235, 4, 30), (236, 3, 26),
  (237, 6, 37), (238, 1, 15), (239, 2, 21), (240, 1, 15)]

private def block240 : List (ℕ × ℕ × ℕ) := [
  (241, 6, 38), (242, 3, 26), (243, 2, 22), (244, 3, 27),
  (245, 2, 22), (246, 3, 27), (247, 6, 38), (248, 6, 38),
  (249, 2, 22), (250, 1, 15), (251, 2, 22), (252, 3, 27),
  (253, 4, 31), (254, 2, 22), (255, 4, 31), (256, 1, 16),
  (257, 6, 39), (258, 4, 32), (259, 10, 50), (260, 2, 22)]

private def block260 : List (ℕ × ℕ × ℕ) := [
  (261, 2, 22), (262, 1, 16), (263, 6, 39), (264, 5, 36),
  (265, 4, 32), (266, 6, 39), (267, 4, 32), (268, 1, 16),
  (269, 12, 56), (270, 1, 16), (271, 6, 40), (272, 5, 36),
  (273, 2, 23), (274, 3, 28), (275, 12, 57), (276, 1, 16),
  (277, 4, 33), (278, 2, 23), (279, 4, 33), (280, 1, 16)]

private def block280 : List (ℕ × ℕ × ℕ) := [
  (281, 2, 23), (282, 1, 16), (283, 6, 41), (284, 2, 23),
  (285, 2, 23), (286, 3, 29), (287, 6, 41), (288, 2, 24),
  (289, 12, 58), (290, 5, 38), (291, 6, 41), (292, 1, 17),
  (293, 2, 24), (294, 3, 29), (295, 4, 34), (296, 2, 24),
  (297, 6, 42), (298, 4, 34), (299, 2, 24), (300, 2, 24)]

private def block300 : List (ℕ × ℕ × ℕ) := [
  (301, 10, 54), (302, 3, 30), (303, 2, 24), (304, 4, 34),
  (305, 6, 42), (306, 1, 17), (307, 4, 35), (308, 2, 24),
  (309, 2, 24), (310, 1, 17), (311, 6, 43), (312, 1, 17),
  (313, 6, 43), (314, 5, 39), (315, 2, 25), (316, 1, 17),
  (317, 26, 90), (318, 10, 56), (319, 4, 35), (320, 2, 25)]

private def block320 : List (ℕ × ℕ × ℕ) := [
  (321, 2, 25), (322, 3, 31), (323, 2, 25), (324, 4, 36),
  (325, 4, 36), (326, 2, 25), (327, 10, 57), (328, 7, 47),
  (329, 2, 25), (330, 1, 18), (331, 6, 44), (332, 3, 31),
  (333, 6, 44), (334, 7, 48), (335, 6, 44), (336, 1, 18),
  (337, 10, 58), (338, 2, 26), (339, 10, 58), (340, 3, 31)]

private def block340 : List (ℕ × ℕ × ℕ) := [
  (341, 2, 26), (342, 6, 45), (343, 4, 37), (344, 3, 32),
  (345, 2, 26), (346, 1, 18), (347, 6, 45), (348, 1, 18),
  (349, 10, 59), (350, 2, 26), (351, 10, 59), (352, 1, 18),
  (353, 14, 70), (354, 2, 26), (355, 6, 46), (356, 3, 32),
  (357, 4, 37), (358, 1, 18), (359, 2, 26), (360, 5, 42)]

private def block360 : List (ℕ × ℕ × ℕ) := [
  (361, 30, 104), (362, 3, 32), (363, 2, 26), (364, 3, 33),
  (365, 26, 97), (366, 1, 19), (367, 6, 46), (368, 11, 63),
  (369, 2, 27), (370, 4, 38), (371, 2, 27), (372, 1, 19),
  (373, 4, 38), (374, 3, 33), (375, 2, 27), (376, 3, 33),
  (377, 14, 72), (378, 1, 19), (379, 12, 67), (380, 2, 27)]

private def block380 : List (ℕ × ℕ × ℕ) := [
  (381, 6, 47), (382, 1, 19), (383, 12, 67), (384, 2, 27),
  (385, 6, 48), (386, 2, 27), (387, 4, 39), (388, 1, 19),
  (389, 42, 127), (390, 3, 34), (391, 6, 48), (392, 15, 76),
  (393, 2, 28), (394, 12, 68), (395, 6, 48), (396, 1, 19),
  (397, 6, 48), (398, 2, 28), (399, 4, 39), (400, 1, 20)]

private def block400 : List (ℕ × ℕ × ℕ) := [
  (401, 12, 69), (402, 4, 40), (403, 4, 40), (404, 2, 28),
  (405, 2, 28), (406, 6, 49), (407, 30, 110), (408, 1, 20),
  (409, 4, 40), (410, 2, 28), (411, 2, 28), (412, 3, 35),
  (413, 2, 28), (414, 2, 28), (415, 28, 107), (416, 3, 35),
  (417, 4, 40), (418, 1, 20), (419, 2, 28), (420, 1, 20)]

private def block420 : List (ℕ × ℕ × ℕ) := [
  (421, 10, 64), (422, 5, 45), (423, 4, 41), (424, 4, 41),
  (425, 6, 50), (426, 2, 29), (427, 4, 41), (428, 2, 29),
  (429, 2, 29), (430, 1, 20), (431, 2, 29), (432, 1, 20),
  (433, 4, 41), (434, 3, 36), (435, 4, 41), (436, 6, 51),
  (437, 20, 93), (438, 1, 20), (439, 10, 66), (440, 2, 29)]

private def block440 : List (ℕ × ℕ × ℕ) := [
  (441, 2, 29), (442, 1, 21), (443, 2, 29), (444, 4, 42),
  (445, 6, 51), (446, 6, 51), (447, 4, 42), (448, 1, 21),
  (449, 14, 79), (450, 4, 42), (451, 6, 52), (452, 6, 52),
  (453, 2, 30), (454, 12, 73), (455, 2, 30), (456, 1, 21),
  (457, 30, 117), (458, 6, 52), (459, 2, 30), (460, 1, 21)]

private def block460 : List (ℕ × ℕ × ℕ) := [
  (461, 6, 52), (462, 1, 21), (463, 12, 74), (464, 2, 30),
  (465, 4, 43), (466, 1, 21), (467, 6, 52), (468, 2, 30),
  (469, 4, 43), (470, 2, 30), (471, 12, 75), (472, 4, 43),
  (473, 2, 30), (474, 3, 37), (475, 4, 43), (476, 2, 30),
  (477, 14, 81), (478, 1, 21), (479, 12, 75), (480, 7, 57)]

private def block480 : List (ℕ × ℕ × ℕ) := [
  (481, 6, 53), (482, 3, 38), (483, 2, 31), (484, 3, 38),
  (485, 2, 31), (486, 1, 22), (487, 4, 44), (488, 2, 31),
  (489, 12, 76), (490, 1, 22), (491, 2, 31), (492, 6, 54),
  (493, 4, 44), (494, 3, 38), (495, 2, 31), (496, 3, 38),
  (497, 14, 83), (498, 1, 22), (499, 4, 44), (500, 6, 54)]

private def block500 : List (ℕ × ℕ × ℕ) := [
  (501, 10, 70), (502, 1, 22), (503, 6, 54), (504, 2, 31),
  (505, 10, 71), (506, 2, 31), (507, 4, 45), (508, 1, 22),
  (509, 2, 31), (510, 2, 31), (511, 6, 55), (512, 15, 87),
  (513, 4, 45), (514, 3, 39), (515, 2, 32), (516, 2, 32),
  (517, 4, 45), (518, 5, 50), (519, 2, 32), (520, 1, 22)]

private def block520 : List (ℕ × ℕ × ℕ) := [
  (521, 78, 201), (522, 1, 22), (523, 10, 72), (524, 2, 32),
  (525, 2, 32), (526, 3, 39), (527, 6, 56), (528, 4, 45),
  (529, 28, 121), (530, 2, 32), (531, 2, 32), (532, 3, 39),
  (533, 12, 79), (534, 2, 32), (535, 4, 46), (536, 3, 40),
  (537, 26, 118), (538, 4, 46), (539, 12, 80), (540, 1, 23)]

private def block540 : List (ℕ × ℕ × ℕ) := [
  (541, 22, 109), (542, 3, 40), (543, 2, 32), (544, 10, 73),
  (545, 2, 33), (546, 1, 23), (547, 10, 73), (548, 2, 33),
  (549, 14, 87), (550, 6, 57), (551, 2, 33), (552, 3, 40),
  (553, 4, 47), (554, 2, 33), (555, 4, 47), (556, 1, 23),
  (557, 6, 57), (558, 2, 33), (559, 4, 47), (560, 5, 52)]

private def block560 : List (ℕ × ℕ × ℕ) := [
  (561, 2, 33), (562, 1, 23), (563, 14, 88), (564, 2, 33),
  (565, 6, 58), (566, 3, 41), (567, 4, 47), (568, 1, 23),
  (569, 12, 82), (570, 1, 23), (571, 10, 75), (572, 5, 53),
  (573, 4, 47), (574, 3, 41), (575, 2, 33), (576, 1, 24),
  (577, 4, 48), (578, 6, 58), (579, 10, 76), (580, 3, 41)]

private def block580 : List (ℕ × ℕ × ℕ) := [
  (581, 2, 34), (582, 3, 41), (583, 4, 48), (584, 3, 41),
  (585, 2, 34), (586, 1, 24), (587, 14, 90), (588, 6, 59),
  (589, 4, 48), (590, 2, 34), (591, 6, 59), (592, 1, 24),
  (593, 2, 34), (594, 3, 42), (595, 4, 48), (596, 2, 34),
  (597, 4, 48), (598, 1, 24), (599, 14, 91), (600, 1, 24)]

private def block600 : List (ℕ × ℕ × ℕ) := [
  (601, 6, 60), (602, 5, 54), (603, 12, 85), (604, 4, 49),
  (605, 6, 60), (606, 1, 24), (607, 6, 60), (608, 2, 34),
  (609, 4, 49), (610, 3, 42), (611, 2, 34), (612, 1, 24),
  (613, 10, 78), (614, 2, 35), (615, 2, 35), (616, 1, 24),
  (617, 60, 192), (618, 1, 24), (619, 4, 49), (620, 3, 43)]

private def block620 : List (ℕ × ℕ × ℕ) := [
  (621, 6, 61), (622, 3, 43), (623, 6, 61), (624, 2, 35),
  (625, 22, 117), (626, 3, 43), (627, 10, 79), (628, 6, 61),
  (629, 2, 35), (630, 1, 25), (631, 10, 79), (632, 6, 61),
  (633, 14, 94), (634, 13, 90), (635, 12, 87), (636, 5, 56),
  (637, 4, 50), (638, 2, 35), (639, 2, 35), (640, 1, 25)]

private def block640 : List (ℕ × ℕ × ℕ) := [
  (641, 2, 35), (642, 1, 25), (643, 12, 87), (644, 2, 35),
  (645, 2, 35), (646, 1, 25), (647, 14, 95), (648, 2, 36),
  (649, 10, 80), (650, 2, 36), (651, 2, 36), (652, 1, 25),
  (653, 2, 36), (654, 4, 51), (655, 4, 51), (656, 12, 88),
  (657, 6, 62), (658, 1, 25), (659, 2, 36), (660, 1, 25)]

private def block660 : List (ℕ × ℕ × ℕ) := [
  (661, 6, 62), (662, 3, 44), (663, 2, 36), (664, 3, 44),
  (665, 14, 96), (666, 3, 44), (667, 6, 63), (668, 11, 85),
  (669, 4, 51), (670, 3, 44), (671, 6, 63), (672, 1, 25),
  (673, 4, 51), (674, 5, 58), (675, 6, 63), (676, 1, 26),
  (677, 14, 97), (678, 4, 52), (679, 10, 82), (680, 2, 36)]

private def block680 : List (ℕ × ℕ × ℕ) := [
  (681, 22, 122), (682, 1, 26), (683, 2, 36), (684, 3, 45),
  (685, 4, 52), (686, 2, 37), (687, 4, 52), (688, 4, 52),
  (689, 12, 90), (690, 1, 26), (691, 10, 83), (692, 5, 58),
  (693, 6, 64), (694, 3, 45), (695, 20, 117), (696, 3, 45),
  (697, 4, 52), (698, 5, 59), (699, 2, 37), (700, 1, 26)]

private def block700 : List (ℕ × ℕ × ℕ) := [
  (701, 30, 145), (702, 5, 59), (703, 6, 64), (704, 2, 37),
  (705, 6, 65), (706, 7, 70), (707, 6, 65), (708, 1, 26),
  (709, 4, 53), (710, 3, 46), (711, 2, 37), (712, 3, 46),
  (713, 2, 37), (714, 2, 37), (715, 4, 53), (716, 2, 37),
  (717, 14, 100), (718, 1, 26), (719, 2, 37), (720, 3, 46)]

private def block720 : List (ℕ × ℕ × ℕ) := [
  (721, 6, 65), (722, 15, 104), (723, 2, 38), (724, 4, 53),
  (725, 2, 38), (726, 1, 26), (727, 4, 53), (728, 11, 89),
  (729, 2, 38), (730, 12, 93), (731, 20, 120), (732, 1, 27),
  (733, 10, 85), (734, 3, 46), (735, 2, 38), (736, 7, 71),
  (737, 6, 66), (738, 1, 27), (739, 4, 54), (740, 2, 38)]

private def block740 : List (ℕ × ℕ × ℕ) := [
  (741, 2, 38), (742, 1, 27), (743, 2, 38), (744, 2, 38),
  (745, 10, 86), (746, 2, 38), (747, 6, 66), (748, 7, 72),
  (749, 2, 38), (750, 1, 27), (751, 6, 67), (752, 5, 61),
  (753, 6, 67), (754, 7, 72), (755, 2, 38), (756, 1, 27),
  (757, 84, 252), (758, 6, 67), (759, 4, 55), (760, 1, 27)]

private def block760 : List (ℕ × ℕ × ℕ) := [
  (761, 2, 39), (762, 3, 47), (763, 12, 95), (764, 3, 47),
  (765, 2, 39), (766, 6, 67), (767, 6, 67), (768, 1, 27),
  (769, 10, 87), (770, 3, 48), (771, 2, 39), (772, 1, 27),
  (773, 6, 68), (774, 2, 39), (775, 6, 68), (776, 2, 39),
  (777, 4, 55), (778, 12, 96), (779, 2, 39), (780, 3, 48)]

private def block780 : List (ℕ × ℕ × ℕ) := [
  (781, 22, 131), (782, 3, 48), (783, 2, 39), (784, 4, 56),
  (785, 2, 39), (786, 1, 28), (787, 6, 68), (788, 6, 68),
  (789, 2, 39), (790, 3, 48), (791, 2, 39), (792, 3, 48),
  (793, 6, 68), (794, 3, 48), (795, 4, 56), (796, 1, 28),
  (797, 6, 69), (798, 2, 39), (799, 22, 132), (800, 2, 40)]

private def block800 : List (ℕ × ℕ × ℕ) := [
  (801, 10, 89), (802, 4, 56), (803, 2, 40), (804, 2, 40),
  (805, 4, 56), (806, 2, 40), (807, 4, 56), (808, 1, 28),
  (809, 2, 40), (810, 1, 28), (811, 10, 90), (812, 3, 49),
  (813, 2, 40), (814, 4, 57), (815, 12, 98), (816, 10, 90),
  (817, 6, 70), (818, 2, 40), (819, 10, 90), (820, 1, 28)]

private def block820 : List (ℕ × ℕ × ℕ) := [
  (821, 20, 128), (822, 1, 28), (823, 10, 90), (824, 3, 49),
  (825, 4, 57), (826, 1, 28), (827, 14, 107), (828, 1, 28),
  (829, 10, 91), (830, 14, 107), (831, 2, 40), (832, 4, 57),
  (833, 2, 40), (834, 2, 40), (835, 6, 70), (836, 15, 111),
  (837, 6, 70), (838, 1, 28), (839, 12, 100), (840, 3, 50)]

private def block840 : List (ℕ × ℕ × ℕ) := [
  (841, 12, 100), (842, 5, 64), (843, 4, 58), (844, 13, 104),
  (845, 12, 100), (846, 2, 41), (847, 4, 58), (848, 2, 41),
  (849, 2, 41), (850, 3, 50), (851, 6, 71), (852, 1, 29),
  (853, 4, 58), (854, 2, 41), (855, 14, 109), (856, 1, 29),
  (857, 26, 149), (858, 1, 29), (859, 22, 137), (860, 2, 41)]

private def block860 : List (ℕ × ℕ × ℕ) := [
  (861, 2, 41), (862, 1, 29), (863, 6, 71), (864, 3, 50),
  (865, 4, 58), (866, 2, 41), (867, 4, 58), (868, 6, 72),
  (869, 12, 102), (870, 2, 41), (871, 6, 72), (872, 3, 51),
  (873, 2, 41), (874, 10, 93), (875, 12, 102), (876, 1, 29),
  (877, 154, 367), (878, 5, 66), (879, 2, 41), (880, 1, 29)]

private def block880 : List (ℕ × ℕ × ℕ) := [
  (881, 26, 151), (882, 1, 29), (883, 4, 59), (884, 5, 66),
  (885, 4, 59), (886, 1, 29), (887, 6, 72), (888, 2, 42),
  (889, 4, 59), (890, 3, 51), (891, 2, 42), (892, 3, 51),
  (893, 2, 42), (894, 2, 42), (895, 4, 59), (896, 3, 51),
  (897, 10, 94), (898, 4, 59), (899, 12, 103), (900, 2, 42)]

private def block900 : List (ℕ × ℕ × ℕ) := [
  (901, 6, 73), (902, 3, 52), (903, 4, 60), (904, 3, 52),
  (905, 2, 42), (906, 1, 30), (907, 6, 73), (908, 6, 73),
  (909, 4, 60), (910, 1, 30), (911, 2, 42), (912, 5, 67),
  (913, 6, 74), (914, 15, 117), (915, 2, 42), (916, 3, 52),
  (917, 6, 74), (918, 1, 30), (919, 4, 60), (920, 6, 74)]

private def block920 : List (ℕ × ℕ × ℕ) := [
  (921, 6, 74), (922, 3, 52), (923, 2, 42), (924, 4, 60),
  (925, 4, 60), (926, 6, 74), (927, 4, 60), (928, 1, 30),
  (929, 12, 105), (930, 2, 43), (931, 10, 96), (932, 3, 52),
  (933, 2, 43), (934, 3, 52), (935, 2, 43), (936, 1, 30),
  (937, 6, 74), (938, 2, 43), (939, 2, 43), (940, 1, 30)]

private def block940 : List (ℕ × ℕ × ℕ) := [
  (941, 6, 75), (942, 4, 61), (943, 6, 75), (944, 2, 43),
  (945, 26, 156), (946, 1, 30), (947, 6, 75), (948, 4, 61),
  (949, 4, 61), (950, 2, 43), (951, 10, 97), (952, 1, 30),
  (953, 2, 43), (954, 7, 81), (955, 4, 61), (956, 2, 43),
  (957, 6, 75), (958, 4, 61), (959, 20, 138), (960, 5, 69)]

private def block960 : List (ℕ × ℕ × ℕ) := [
  (961, 22, 145), (962, 3, 53), (963, 4, 62), (964, 15, 120),
  (965, 2, 43), (966, 1, 31), (967, 28, 164), (968, 12, 107),
  (969, 4, 62), (970, 1, 31), (971, 6, 76), (972, 3, 54),
  (973, 6, 76), (974, 2, 44), (975, 2, 44), (976, 1, 31),
  (977, 14, 116), (978, 6, 76), (979, 4, 62), (980, 6, 76)]

private def block980 : List (ℕ × ℕ × ℕ) := [
  (981, 10, 99), (982, 1, 31), (983, 14, 117), (984, 3, 54),
  (985, 10, 99), (986, 2, 44), (987, 6, 76), (988, 7, 83),
  (989, 2, 44), (990, 1, 31), (991, 22, 147), (992, 6, 77),
  (993, 2, 44), (994, 7, 83), (995, 12, 109), (996, 1, 31),
  (997, 4, 63), (998, 2, 44), (999, 2, 44), (1000, 3, 54)]

private theorem batch_bound (rows : List (ℕ × ℕ × ℕ)) (lo : ℕ)
    (oks : rows.all checkRow = true) (cover : rows.map Prod.fst = List.range' lo 20)
    {m : ℕ} (hm : lo ≤ m) (hm' : m < lo+20) :
    ∃ j : ℕ, j ∣ 60060 ∧ (m*j+1).Prime := by
  have mem : m ∈ rows.map Prod.fst := by
    rw [cover,List.mem_range']
    exact ⟨m-lo,by omega,by omega⟩
  obtain ⟨⟨a,j,b⟩,hr,rfl⟩ := List.mem_map.mp mem
  have hv := List.all_eq_true.mp oks _ hr
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at hv
  exact ⟨j,hv.1,trial_prime hv.2⟩

set_option maxRecDepth 4096 in
private theorem ok0 : block0.all checkRow = true := rfl
set_option maxRecDepth 4096 in
private theorem ok20 : block20.all checkRow = true := rfl
set_option maxRecDepth 4096 in
private theorem ok40 : block40.all checkRow = true := rfl
set_option maxRecDepth 4096 in
private theorem ok60 : block60.all checkRow = true := rfl
set_option maxRecDepth 4096 in
private theorem ok80 : block80.all checkRow = true := rfl
set_option maxRecDepth 4096 in
private theorem ok100 : block100.all checkRow = true := rfl
set_option maxRecDepth 4096 in
private theorem ok120 : block120.all checkRow = true := rfl
set_option maxRecDepth 4096 in
private theorem ok140 : block140.all checkRow = true := rfl
set_option maxRecDepth 4096 in
private theorem ok160 : block160.all checkRow = true := rfl
set_option maxRecDepth 4096 in
private theorem ok180 : block180.all checkRow = true := rfl
set_option maxRecDepth 4096 in
private theorem ok200 : block200.all checkRow = true := rfl
set_option maxRecDepth 4096 in
private theorem ok220 : block220.all checkRow = true := rfl
set_option maxRecDepth 4096 in
private theorem ok240 : block240.all checkRow = true := rfl
set_option maxRecDepth 4096 in
private theorem ok260 : block260.all checkRow = true := rfl
set_option maxRecDepth 4096 in
private theorem ok280 : block280.all checkRow = true := rfl
set_option maxRecDepth 4096 in
private theorem ok300 : block300.all checkRow = true := rfl
set_option maxRecDepth 4096 in
private theorem ok320 : block320.all checkRow = true := rfl
set_option maxRecDepth 4096 in
private theorem ok340 : block340.all checkRow = true := rfl
set_option maxRecDepth 4096 in
private theorem ok360 : block360.all checkRow = true := rfl
set_option maxRecDepth 4096 in
private theorem ok380 : block380.all checkRow = true := rfl
set_option maxRecDepth 4096 in
private theorem ok400 : block400.all checkRow = true := rfl
set_option maxRecDepth 4096 in
private theorem ok420 : block420.all checkRow = true := rfl
set_option maxRecDepth 4096 in
private theorem ok440 : block440.all checkRow = true := rfl
set_option maxRecDepth 4096 in
private theorem ok460 : block460.all checkRow = true := rfl
set_option maxRecDepth 4096 in
private theorem ok480 : block480.all checkRow = true := rfl
set_option maxRecDepth 4096 in
private theorem ok500 : block500.all checkRow = true := rfl
set_option maxRecDepth 4096 in
private theorem ok520 : block520.all checkRow = true := rfl
set_option maxRecDepth 4096 in
private theorem ok540 : block540.all checkRow = true := rfl
set_option maxRecDepth 4096 in
private theorem ok560 : block560.all checkRow = true := rfl
set_option maxRecDepth 4096 in
private theorem ok580 : block580.all checkRow = true := rfl
set_option maxRecDepth 4096 in
private theorem ok600 : block600.all checkRow = true := rfl
set_option maxRecDepth 4096 in
private theorem ok620 : block620.all checkRow = true := rfl
set_option maxRecDepth 4096 in
private theorem ok640 : block640.all checkRow = true := rfl
set_option maxRecDepth 4096 in
private theorem ok660 : block660.all checkRow = true := rfl
set_option maxRecDepth 4096 in
private theorem ok680 : block680.all checkRow = true := rfl
set_option maxRecDepth 4096 in
private theorem ok700 : block700.all checkRow = true := rfl
set_option maxRecDepth 4096 in
private theorem ok720 : block720.all checkRow = true := rfl
set_option maxRecDepth 4096 in
private theorem ok740 : block740.all checkRow = true := rfl
set_option maxRecDepth 4096 in
private theorem ok760 : block760.all checkRow = true := rfl
set_option maxRecDepth 4096 in
private theorem ok780 : block780.all checkRow = true := rfl
set_option maxRecDepth 4096 in
private theorem ok800 : block800.all checkRow = true := rfl
set_option maxRecDepth 4096 in
private theorem ok820 : block820.all checkRow = true := rfl
set_option maxRecDepth 4096 in
private theorem ok840 : block840.all checkRow = true := rfl
set_option maxRecDepth 4096 in
private theorem ok860 : block860.all checkRow = true := rfl
set_option maxRecDepth 4096 in
private theorem ok880 : block880.all checkRow = true := rfl
set_option maxRecDepth 4096 in
private theorem ok900 : block900.all checkRow = true := rfl
set_option maxRecDepth 4096 in
private theorem ok920 : block920.all checkRow = true := rfl
set_option maxRecDepth 4096 in
private theorem ok940 : block940.all checkRow = true := rfl
set_option maxRecDepth 4096 in
private theorem ok960 : block960.all checkRow = true := rfl
set_option maxRecDepth 4096 in
private theorem ok980 : block980.all checkRow = true := rfl

set_option maxHeartbeats 2000000 in
private theorem small_prime {m : ℕ} (hm : 0 < m) (hm' : m ≤ 1000) :
    ∃ j : ℕ, j ∣ 60060 ∧ (m*j+1).Prime := by
  let e := (m-1)/20
  have he : (m-1)/20 = e := rfl
  have h : e ≤ 49 := by omega
  interval_cases e
  · exact batch_bound block0 1 ok0 rfl (by omega) (by omega)
  · exact batch_bound block20 21 ok20 rfl (by omega) (by omega)
  · exact batch_bound block40 41 ok40 rfl (by omega) (by omega)
  · exact batch_bound block60 61 ok60 rfl (by omega) (by omega)
  · exact batch_bound block80 81 ok80 rfl (by omega) (by omega)
  · exact batch_bound block100 101 ok100 rfl (by omega) (by omega)
  · exact batch_bound block120 121 ok120 rfl (by omega) (by omega)
  · exact batch_bound block140 141 ok140 rfl (by omega) (by omega)
  · exact batch_bound block160 161 ok160 rfl (by omega) (by omega)
  · exact batch_bound block180 181 ok180 rfl (by omega) (by omega)
  · exact batch_bound block200 201 ok200 rfl (by omega) (by omega)
  · exact batch_bound block220 221 ok220 rfl (by omega) (by omega)
  · exact batch_bound block240 241 ok240 rfl (by omega) (by omega)
  · exact batch_bound block260 261 ok260 rfl (by omega) (by omega)
  · exact batch_bound block280 281 ok280 rfl (by omega) (by omega)
  · exact batch_bound block300 301 ok300 rfl (by omega) (by omega)
  · exact batch_bound block320 321 ok320 rfl (by omega) (by omega)
  · exact batch_bound block340 341 ok340 rfl (by omega) (by omega)
  · exact batch_bound block360 361 ok360 rfl (by omega) (by omega)
  · exact batch_bound block380 381 ok380 rfl (by omega) (by omega)
  · exact batch_bound block400 401 ok400 rfl (by omega) (by omega)
  · exact batch_bound block420 421 ok420 rfl (by omega) (by omega)
  · exact batch_bound block440 441 ok440 rfl (by omega) (by omega)
  · exact batch_bound block460 461 ok460 rfl (by omega) (by omega)
  · exact batch_bound block480 481 ok480 rfl (by omega) (by omega)
  · exact batch_bound block500 501 ok500 rfl (by omega) (by omega)
  · exact batch_bound block520 521 ok520 rfl (by omega) (by omega)
  · exact batch_bound block540 541 ok540 rfl (by omega) (by omega)
  · exact batch_bound block560 561 ok560 rfl (by omega) (by omega)
  · exact batch_bound block580 581 ok580 rfl (by omega) (by omega)
  · exact batch_bound block600 601 ok600 rfl (by omega) (by omega)
  · exact batch_bound block620 621 ok620 rfl (by omega) (by omega)
  · exact batch_bound block640 641 ok640 rfl (by omega) (by omega)
  · exact batch_bound block660 661 ok660 rfl (by omega) (by omega)
  · exact batch_bound block680 681 ok680 rfl (by omega) (by omega)
  · exact batch_bound block700 701 ok700 rfl (by omega) (by omega)
  · exact batch_bound block720 721 ok720 rfl (by omega) (by omega)
  · exact batch_bound block740 741 ok740 rfl (by omega) (by omega)
  · exact batch_bound block760 761 ok760 rfl (by omega) (by omega)
  · exact batch_bound block780 781 ok780 rfl (by omega) (by omega)
  · exact batch_bound block800 801 ok800 rfl (by omega) (by omega)
  · exact batch_bound block820 821 ok820 rfl (by omega) (by omega)
  · exact batch_bound block840 841 ok840 rfl (by omega) (by omega)
  · exact batch_bound block860 861 ok860 rfl (by omega) (by omega)
  · exact batch_bound block880 881 ok880 rfl (by omega) (by omega)
  · exact batch_bound block900 901 ok900 rfl (by omega) (by omega)
  · exact batch_bound block920 921 ok920 rfl (by omega) (by omega)
  · exact batch_bound block940 941 ok940 rfl (by omega) (by omega)
  · exact batch_bound block960 961 ok960 rfl (by omega) (by omega)
  · exact batch_bound block980 981 ok980 rfl (by omega) (by omega)

private def Ready (m : ℕ) (S : Finset ℕ) : Prop :=
  ∀ r ∈ S, r.Prime ∧ r-1 ∣ 2 * m * ∏ s ∈ S, s

private theorem enlarge {m n : ℕ} {S T : Finset ℕ}
    (hd : m ∣ n) (hs : S ⊆ T) (h : Ready m S) {r : ℕ} (hr : r ∈ S) :
    r.Prime ∧ r-1 ∣ 2*n*∏ s ∈ T, s :=
  ⟨(h r hr).1, (h r hr).2.trans (Nat.mul_dvd_mul (Nat.mul_dvd_mul_left _ hd)
    (Finset.prod_dvd_prod_of_subset S T (fun i => i) hs))⟩

private theorem small_prime_set {m : ℕ} (hm : 0 < m) (hm' : m ≤ 1000) :
    ∃ S : Finset ℕ, Ready m S ∧ ∃ q ∈ S, m ∣ q-1 := by
  obtain ⟨j,hj,hq⟩ := small_prime hm hm'
  let B : Finset ℕ := {2,3,5,7,11,13}
  have hb : Ready 1 B := by unfold Ready B; decide
  let S := insert (m*j+1) B
  have sub : B ⊆ S := Finset.subset_insert _ _
  refine ⟨S,?_,m*j+1,Finset.mem_insert_self _ _,by simp⟩
  intro r hr
  rcases Finset.mem_insert.mp hr with rfl | hr
  · refine ⟨hq,?_⟩
    rw [Nat.add_sub_cancel,mul_comm 2,mul_assoc]
    apply Nat.mul_dvd_mul_left
    have hb' : (60060:ℕ) = 2*∏ s ∈ B, s := by unfold B; decide
    rw [hb'] at hj
    exact hj.trans (Nat.mul_dvd_mul_left _ (Finset.prod_dvd_prod_of_subset B S (fun i => i) sub))
  · exact enlarge (one_dvd _) sub hb hr

private def weight (n r : ℕ) : ℕ := n.factorization r + if r = 2 then 2 else 1

private theorem weight_pos (n r : ℕ) : 0 < weight n r := by
  unfold weight; split <;> omega

private theorem local_formula {r : ℕ} (hr : r.Prime) (n : ℕ) :
    carmichael ((r ^ weight n r)^2) =
      r ^ (n.factorization r + weight n r) * (r-1) := by
  rw [← pow_mul]
  by_cases h : r = 2
  · subst r
    simp only [weight, if_true]
    rw [carmichael_two_pow_of_ne_two (by omega)]
    rw [show (n.factorization 2+2)*2-2 = n.factorization 2+(n.factorization 2+2) by omega]
    simp
  · rw [carmichael_pow_of_prime_ne_two _ hr h, Nat.totient_prime_pow hr
      (by have := weight_pos n r; omega)]
    simp only [weight, if_neg h]
    rw [show (n.factorization r+1)*2-1 = n.factorization r+(n.factorization r+1) by omega]

private theorem construct {n : ℕ} (hn : 0 < n) (S : Finset ℕ)
    (h2 : 2 ∈ S) (hready : Ready n S)
    (cover : ∀ p ∈ n.primeFactors, p ∉ S → ∃ q ∈ S, p ^ n.factorization p ∣ q-1) :
    ∃ k : ℕ, 0 < k ∧ carmichael (k ^ 2) = n * k := by
  let k := ∏ r ∈ S, r ^ weight n r
  have kp : 0 < k := Finset.prod_pos fun i hi => pow_pos (hready i hi).1.pos _
  have f : ∀ p : ℕ, k.factorization p = if p ∈ S then weight n p else 0 := by
    intro p
    unfold k
    rw [Nat.factorization_prod_apply (fun r hr => pow_ne_zero _ (hready r hr).1.ne_zero)]
    calc
      _ = ∑ r ∈ S, if r = p then weight n r else 0 := by
        apply Finset.sum_congr rfl
        intro r hr
        rw [(hready r hr).1.factorization_pow,Finsupp.single_apply]
      _ = _ := by simp
  have parts : 2*(∏ s ∈ S, s) ∣ k := by
    have e : (∏ r ∈ S, if r = 2 then (2:ℕ) else 1) = 2 := by simp [h2]
    rw [← e,← Finset.prod_mul_distrib]
    apply Finset.prod_dvd_prod_of_dvd
    intro r _
    by_cases h : r = 2
    · subst r; simp only [weight,if_true]
      rw [← sq]
      exact pow_dvd_pow _ (by omega)
    · simp [h,weight]
  have pre : ∀ r ∈ S, r-1 ∣ n*k := by
    intro r hr
    apply (hready r hr).2.trans
    rw [mul_comm 2, mul_assoc]
    exact Nat.mul_dvd_mul_left _ parts
  have pair : Set.Pairwise (S : Set ℕ) (fun r s =>
      Nat.Coprime ((r ^ weight n r)^2) ((s ^ weight n s)^2)) := by
    intro r hr s hs hne
    have hc := (Nat.coprime_primes (hready r hr).1 (hready s hs).1).mpr hne
    exact (((hc.pow_left _).pow_right _).pow_left _).pow_right _
  have form : carmichael (k^2) = S.lcm (fun r => carmichael ((r ^ weight n r)^2)) := by
    unfold k
    rw [← Finset.prod_pow]
    exact carmichael_finsetProd (f:=fun r => (r ^ weight n r)^2) pair
  have lower : ∀ r ∈ S, r ^ (n.factorization r + weight n r) * (r-1) ∣
      carmichael (k^2) := by
    intro r hr
    rw [form,← local_formula (hready r hr).1]
    exact Finset.dvd_lcm hr
  refine ⟨k,kp,Nat.dvd_antisymm ?_ ?_⟩
  · rw [form]
    apply Finset.lcm_dvd
    intro r hr
    have pr := (hready r hr).1
    rw [local_formula pr]
    have hc : r.Coprime (r-1) := (Nat.coprime_self_sub_right pr.one_lt.le).2 (by simp)
    apply (hc.pow_left _).mul_dvd_of_dvd_of_dvd _ (pre r hr)
    rw [pow_add]
    exact Nat.mul_dvd_mul (Nat.ordProj_dvd n r)
      (Finset.dvd_prod_of_mem (fun s => s ^ weight n s) hr)
  · rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p a hp hd
    have ha := (hp.pow_dvd_iff_le_factorization (Nat.mul_pos hn kp).ne').mp hd
    rw [Nat.factorization_mul hn.ne' kp.ne',Finsupp.add_apply,f] at ha
    by_cases hin : p ∈ S
    · rw [if_pos hin] at ha
      exact (pow_dvd_pow p ha).trans ((dvd_mul_right _ _).trans (lower p hin))
    · rw [if_neg hin,add_zero] at ha
      by_cases hpn : p ∈ n.primeFactors
      · obtain ⟨q,hq,hdq⟩ := cover p hpn hin
        exact (pow_dvd_pow p ha).trans (hdq.trans ((dvd_mul_left _ _).trans (lower q hq)))
      · have hnot : ¬ p ∣ n := fun h => hpn (Nat.mem_primeFactors.mpr ⟨hp,h,hn.ne'⟩)
        rw [Nat.factorization_eq_zero_of_not_dvd hnot] at ha
        simp [show a = 0 by omega]

theorem OMA.solution : OMA.R_oeis_a341860_R1_H2_R1.H1 := by
  intro n hn hyp
  have one_set : ∀ p ∈ n.primeFactors, ∃ T : Finset ℕ, Ready n T ∧
      (p ∈ T ∨ ∃ q ∈ T, p ^ n.factorization p ∣ q-1) := by
    intro p hp
    have hd : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
    by_cases h : ∃ T : Finset ℕ, p ∈ T ∧ ∀ r ∈ T, r.Prime ∧ r-1 ∣ 2*∏ s ∈ T, s
    · obtain ⟨T,hpT,hT⟩ := h
      have ht : Ready 1 T := by simpa [Ready] using hT
      exact ⟨T,fun _ hr => enlarge (one_dvd n) (Finset.Subset.refl T) ht hr,Or.inl hpT⟩
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact h ⟨{2},by simp,by decide⟩
    have hs : ∃ T : Finset ℕ, Ready (p ^ n.factorization p) T ∧
        ∃ q ∈ T, p ^ n.factorization p ∣ q-1 := by
      by_cases hl : 1000 < p ^ n.factorization p
      · exact hyp p hp hp2 hl h
      · exact small_prime_set (pow_pos (Nat.mem_primeFactors.mp hp).1.pos _) (by omega)
    obtain ⟨T,hT,hq⟩ := hs
    exact ⟨T,fun _ hr => enlarge hd (Finset.Subset.refl T) hT hr,Or.inr hq⟩
  choose! T hready hcover using one_set
  let S := insert 2 (n.primeFactors.biUnion T)
  have sub : ∀ p ∈ n.primeFactors, T p ⊆ S := by
    intro p hp q hq
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨p,hp,hq⟩)
  apply construct hn S (Finset.mem_insert_self _ _)
  · intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact ⟨Nat.prime_two,one_dvd _⟩
    obtain ⟨p,hp,hpr⟩ := Finset.mem_biUnion.mp hr
    exact enlarge (dvd_refl n) (sub p hp) (hready p hp) hpr
  · intro p hp hpout
    rcases hcover p hp with hmem | ⟨q,hq,hd⟩
    · exact (hpout (sub p hp hmem)).elim
    · exact ⟨q,sub p hp hq,hd⟩
