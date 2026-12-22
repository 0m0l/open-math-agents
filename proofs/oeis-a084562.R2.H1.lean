import OMAReductions.R_oeis_a084562_R2

-- Agent: codex
-- Model: gpt-6.2-astra

namespace A084562Proof
open OMA.S_oeis_a084562

private def trial (n : ℕ) : Prop :=
  2 ≤ n ∧ ∀ d ∈ List.range 43, d + 2 < n → n % (d + 2) ≠ 0

private instance (n : ℕ) : Decidable (trial n) := by
  unfold trial
  infer_instance

private theorem trial_sound {n : ℕ} (h : trial n) (hn : n < 2025) : n.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1, ?_⟩
  intro d hd hds hdvd
  have hs : n.sqrt < 45 := Nat.sqrt_lt.mpr (by omega)
  have hd' : d - 2 ∈ List.range 43 := List.mem_range.mpr (by omega)
  have := h.2 (d-2) hd'
  have he : d - 2 + 2 = d := by omega
  rw [he] at this
  have hlt : d < n := lt_of_le_of_lt hds (Nat.sqrt_lt.mpr (by nlinarith [h.1]))
  exact this (by omega) (Nat.mod_eq_zero_of_dvd hdvd)

private def pairOK (n p : ℕ) : Prop :=
  n < 2025 ∧ p ≤ n - p ∧ p % 2 = 1 ∧ (n - p) % 2 = 1 ∧ trial p ∧ trial (n - p)

private instance (n p : ℕ) : Decidable (pairOK n p) := by
  unfold pairOK
  infer_instance

private def rowOK (v : ℕ × ℕ × ℕ × ℕ) : Prop :=
  v.2.1 < v.2.2.1 ∧ v.2.2.1 < v.2.2.2 ∧
  pairOK v.1 v.2.1 ∧ pairOK v.1 v.2.2.1 ∧ pairOK v.1 v.2.2.2

private instance (v : ℕ × ℕ × ℕ × ℕ) : Decidable (rowOK v) := by
  unfold rowOK
  infer_instance

private def c0 : List (ℕ × ℕ × ℕ × ℕ) := [
  (70, 3, 11, 17),
  (72, 5, 11, 13),
  (74, 3, 7, 13),
  (76, 3, 5, 17),
  (78, 5, 7, 11),
  (80, 7, 13, 19),
  (82, 3, 11, 23),
  (84, 5, 11, 13),
  (86, 3, 7, 13),
  (88, 5, 17, 29),
  (90, 7, 11, 17),
  (92, 3, 13, 19),
  (94, 5, 11, 23),
  (96, 7, 13, 17),
  (98, 19, 31, 37),
  (100, 3, 11, 17)
]
private theorem c0_ok : ∀ v ∈ c0, rowOK v := by decide

private def c1 : List (ℕ × ℕ × ℕ × ℕ) := [
  (102, 5, 13, 19),
  (104, 3, 7, 31),
  (106, 3, 5, 17),
  (108, 5, 7, 11),
  (110, 3, 7, 13),
  (112, 3, 5, 11),
  (114, 5, 7, 11),
  (116, 3, 7, 13),
  (118, 5, 11, 17),
  (120, 7, 11, 13),
  (122, 13, 19, 43),
  (124, 11, 17, 23),
  (126, 13, 17, 19),
  (128, 19, 31, 61),
  (130, 3, 17, 23),
  (132, 5, 19, 23)
]
private theorem c1_ok : ∀ v ∈ c1, rowOK v := by decide

private def c2 : List (ℕ × ℕ × ℕ × ℕ) := [
  (134, 3, 7, 31),
  (136, 5, 23, 29),
  (138, 7, 11, 29),
  (140, 3, 13, 31),
  (142, 3, 5, 11),
  (144, 5, 7, 13),
  (146, 7, 19, 37),
  (148, 11, 17, 41),
  (150, 11, 13, 19),
  (152, 3, 13, 43),
  (154, 3, 5, 17),
  (156, 5, 7, 17),
  (158, 7, 19, 31),
  (160, 3, 11, 23),
  (162, 5, 11, 13),
  (164, 7, 13, 37)
]
private theorem c2_ok : ∀ v ∈ c2, rowOK v := by decide

private def c3 : List (ℕ × ℕ × ℕ × ℕ) := [
  (166, 3, 17, 29),
  (168, 5, 11, 17),
  (170, 3, 7, 13),
  (172, 5, 23, 41),
  (174, 7, 11, 17),
  (176, 3, 13, 19),
  (178, 5, 11, 29),
  (180, 7, 13, 17),
  (182, 3, 19, 31),
  (184, 3, 5, 11),
  (186, 5, 7, 13),
  (188, 7, 31, 37),
  (190, 11, 17, 23),
  (192, 11, 13, 19),
  (194, 3, 13, 31),
  (196, 3, 5, 17)
]
private theorem c3_ok : ∀ v ∈ c3, rowOK v := by decide

private def c4 : List (ℕ × ℕ × ℕ × ℕ) := [
  (198, 5, 7, 17),
  (200, 3, 7, 19),
  (202, 3, 5, 11),
  (204, 5, 7, 11),
  (206, 7, 13, 43),
  (208, 11, 17, 29),
  (210, 11, 13, 17),
  (212, 13, 19, 31),
  (214, 3, 17, 23),
  (216, 5, 17, 19),
  (218, 7, 19, 37),
  (220, 23, 29, 41),
  (222, 11, 23, 29),
  (224, 13, 31, 43),
  (226, 3, 29, 47),
  (228, 5, 17, 29)
]
private theorem c4_ok : ∀ v ∈ c4, rowOK v := by decide

private def c5 : List (ℕ × ℕ × ℕ × ℕ) := [
  (230, 3, 7, 19),
  (232, 3, 5, 41),
  (234, 5, 7, 11),
  (236, 3, 7, 13),
  (238, 5, 11, 41),
  (240, 7, 11, 13),
  (242, 3, 13, 19),
  (244, 3, 5, 11),
  (246, 5, 7, 13),
  (248, 7, 19, 37),
  (250, 11, 17, 23),
  (252, 11, 13, 19),
  (254, 3, 13, 31),
  (256, 5, 17, 23),
  (258, 7, 17, 19),
  (260, 3, 19, 31)
]
private theorem c5_ok : ∀ v ∈ c5, rowOK v := by decide

private def c6 : List (ℕ × ℕ × ℕ × ℕ) := [
  (262, 5, 11, 23),
  (264, 7, 13, 23),
  (266, 3, 37, 43),
  (268, 5, 11, 17),
  (270, 7, 13, 19),
  (272, 3, 31, 43),
  (274, 3, 5, 11),
  (276, 5, 7, 13),
  (278, 7, 37, 67),
  (280, 3, 11, 17),
  (282, 5, 11, 13),
  (284, 3, 7, 13),
  (286, 3, 5, 17),
  (288, 5, 7, 11),
  (290, 7, 13, 19),
  (292, 11, 23, 29)
]
private theorem c6_ok : ∀ v ∈ c6, rowOK v := by decide

private def c7 : List (ℕ × ℕ × ℕ × ℕ) := [
  (294, 11, 13, 17),
  (296, 3, 13, 19),
  (298, 5, 17, 29),
  (300, 7, 17, 19),
  (302, 19, 31, 61),
  (304, 11, 23, 41),
  (306, 13, 23, 29),
  (308, 31, 37, 67),
  (310, 3, 17, 29),
  (312, 5, 19, 29),
  (314, 3, 7, 31),
  (316, 3, 5, 23),
  (318, 5, 7, 11),
  (320, 3, 7, 13),
  (322, 5, 11, 29),
  (324, 7, 11, 13)
]
private theorem c7_ok : ∀ v ∈ c7, rowOK v := by decide

private def c8 : List (ℕ × ℕ × ℕ × ℕ) := [
  (326, 13, 19, 43),
  (328, 11, 17, 47),
  (330, 13, 17, 19),
  (332, 19, 61, 103),
  (334, 3, 17, 23),
  (336, 5, 19, 23),
  (338, 7, 31, 61),
  (340, 3, 23, 29),
  (342, 5, 11, 29),
  (344, 7, 13, 31),
  (346, 29, 53, 83),
  (348, 11, 17, 31),
  (350, 3, 13, 19),
  (352, 3, 5, 41),
  (354, 5, 7, 17),
  (356, 3, 7, 19)
]
private theorem c8_ok : ∀ v ∈ c8, rowOK v := by decide

private def c9 : List (ℕ × ℕ × ℕ × ℕ) := [
  (358, 5, 11, 41),
  (360, 7, 11, 13),
  (362, 3, 13, 31),
  (364, 5, 11, 17),
  (366, 7, 13, 17),
  (368, 19, 31, 37),
  (370, 3, 11, 17),
  (372, 5, 13, 19),
  (374, 7, 37, 43),
  (376, 3, 17, 23),
  (378, 5, 11, 19),
  (380, 7, 13, 31),
  (382, 3, 23, 29),
  (384, 5, 11, 17),
  (386, 3, 7, 13),
  (388, 5, 29, 41)
]
private theorem c9_ok : ∀ v ∈ c9, rowOK v := by decide

private def c10 : List (ℕ × ℕ × ℕ × ℕ) := [
  (390, 7, 11, 17),
  (392, 3, 13, 19),
  (394, 5, 11, 41),
  (396, 7, 13, 17),
  (398, 19, 31, 61),
  (400, 3, 11, 17),
  (402, 5, 13, 19),
  (404, 3, 7, 31),
  (406, 5, 17, 23),
  (408, 7, 11, 19),
  (410, 13, 31, 37),
  (412, 3, 11, 23),
  (414, 5, 13, 17),
  (416, 7, 19, 37),
  (418, 17, 29, 59),
  (420, 11, 19, 23)
]
private theorem c10_ok : ∀ v ∈ c10, rowOK v := by decide

private def c11 : List (ℕ × ℕ × ℕ × ℕ) := [
  (422, 3, 13, 43),
  (424, 3, 5, 23),
  (426, 5, 7, 17),
  (428, 7, 19, 31),
  (430, 11, 29, 41),
  (432, 11, 13, 23),
  (434, 3, 13, 37),
  (436, 3, 5, 17),
  (438, 5, 7, 17),
  (440, 7, 19, 31),
  (442, 3, 11, 23),
  (444, 5, 11, 13),
  (446, 3, 7, 13),
  (448, 5, 17, 29),
  (450, 7, 11, 17),
  (452, 3, 13, 19)
]
private theorem c11_ok : ∀ v ∈ c11, rowOK v := by decide

private def c12 : List (ℕ × ℕ × ℕ × ℕ) := [
  (454, 5, 11, 23),
  (456, 7, 13, 17),
  (458, 19, 37, 61),
  (460, 3, 11, 17),
  (462, 5, 13, 19),
  (464, 3, 7, 31),
  (466, 3, 5, 17),
  (468, 5, 7, 11),
  (470, 3, 7, 13),
  (472, 5, 11, 23),
  (474, 7, 11, 13),
  (476, 13, 19, 37),
  (478, 11, 17, 29),
  (480, 13, 17, 19),
  (482, 3, 19, 43),
  (484, 5, 17, 23)
]
private theorem c12_ok : ∀ v ∈ c12, rowOK v := by decide

private def c13 : List (ℕ × ℕ × ℕ × ℕ) := [
  (486, 7, 19, 23),
  (488, 31, 67, 79),
  (490, 3, 11, 23),
  (492, 5, 13, 29),
  (494, 3, 7, 31),
  (496, 5, 17, 29),
  (498, 7, 11, 19),
  (500, 13, 37, 43),
  (502, 3, 11, 23),
  (504, 5, 13, 17),
  (506, 3, 7, 19),
  (508, 5, 17, 29),
  (510, 7, 11, 19),
  (512, 3, 13, 73),
  (514, 5, 11, 23),
  (516, 7, 13, 17)
]
private theorem c13_ok : ∀ v ∈ c13, rowOK v := by decide

private def c14 : List (ℕ × ℕ × ℕ × ℕ) := [
  (518, 19, 31, 61),
  (520, 11, 17, 29),
  (522, 13, 19, 23),
  (524, 3, 37, 61),
  (526, 3, 5, 17),
  (528, 5, 7, 19),
  (530, 7, 31, 43),
  (532, 11, 23, 29),
  (534, 11, 13, 31),
  (536, 13, 37, 73),
  (538, 17, 29, 47),
  (540, 17, 19, 31),
  (542, 19, 43, 79),
  (544, 3, 23, 41),
  (546, 5, 23, 37),
  (548, 7, 61, 109)
]
private theorem c14_ok : ∀ v ∈ c14, rowOK v := by decide

private def c15 : List (ℕ × ℕ × ℕ × ℕ) := [
  (550, 3, 29, 41),
  (552, 5, 11, 29),
  (554, 7, 13, 31),
  (556, 47, 53, 89),
  (558, 11, 17, 37),
  (560, 3, 13, 19),
  (562, 5, 41, 53),
  (564, 7, 17, 23),
  (566, 3, 19, 43),
  (568, 5, 11, 47),
  (570, 7, 13, 23),
  (572, 3, 31, 73),
  (574, 3, 5, 11),
  (576, 5, 7, 13),
  (578, 7, 31, 37),
  (580, 3, 11, 17)
]
private theorem c15_ok : ∀ v ∈ c15, rowOK v := by decide

private def c16 : List (ℕ × ℕ × ℕ × ℕ) := [
  (582, 5, 11, 13),
  (584, 7, 13, 37),
  (586, 17, 23, 29),
  (588, 11, 17, 19),
  (590, 3, 13, 19),
  (592, 5, 23, 29),
  (594, 7, 17, 23),
  (596, 3, 19, 73),
  (598, 5, 11, 29),
  (600, 7, 13, 23),
  (602, 3, 31, 61),
  (604, 3, 5, 11),
  (606, 5, 7, 13),
  (608, 7, 31, 37),
  (610, 3, 11, 17),
  (612, 5, 11, 13)
]
private theorem c16_ok : ∀ v ∈ c16, rowOK v := by decide

private def c17 : List (ℕ × ℕ × ℕ × ℕ) := [
  (614, 7, 13, 37),
  (616, 3, 17, 23),
  (618, 5, 11, 17),
  (620, 3, 7, 13),
  (622, 3, 5, 23),
  (624, 5, 7, 11),
  (626, 7, 13, 19),
  (628, 11, 29, 41),
  (630, 11, 13, 17),
  (632, 13, 19, 31),
  (634, 3, 17, 41),
  (636, 5, 17, 19),
  (638, 7, 19, 31),
  (640, 23, 41, 47),
  (642, 11, 23, 29),
  (644, 3, 13, 31)
]
private theorem c17_ok : ∀ v ∈ c17, rowOK v := by decide

private def c18 : List (ℕ × ℕ × ℕ × ℕ) := [
  (646, 3, 5, 29),
  (648, 5, 7, 17),
  (650, 3, 7, 19),
  (652, 5, 11, 53),
  (654, 7, 11, 13),
  (656, 3, 13, 37),
  (658, 5, 11, 17),
  (660, 7, 13, 17),
  (662, 3, 19, 31),
  (664, 3, 5, 11),
  (666, 5, 7, 13),
  (668, 7, 37, 61),
  (670, 11, 17, 23),
  (672, 11, 13, 19),
  (674, 13, 31, 43),
  (676, 3, 17, 23)
]
private theorem c18_ok : ∀ v ∈ c18, rowOK v := by decide

private def c19 : List (ℕ × ℕ × ℕ × ℕ) := [
  (678, 5, 17, 19),
  (680, 3, 7, 19),
  (682, 5, 23, 29),
  (684, 7, 11, 23),
  (686, 3, 13, 43),
  (688, 5, 11, 29),
  (690, 7, 13, 17),
  (692, 19, 31, 61),
  (694, 3, 11, 17),
  (696, 5, 13, 19),
  (698, 7, 37, 67),
  (700, 17, 23, 41),
  (702, 11, 19, 29),
  (704, 3, 13, 31),
  (706, 5, 23, 29),
  (708, 7, 17, 31)
]
private theorem c19_ok : ∀ v ∈ c19, rowOK v := by decide

private def c20 : List (ℕ × ℕ × ℕ × ℕ) := [
  (710, 19, 37, 67),
  (712, 3, 11, 29),
  (714, 5, 13, 23),
  (716, 7, 43, 73),
  (718, 17, 41, 59),
  (720, 11, 19, 29),
  (722, 3, 13, 31),
  (724, 5, 23, 41),
  (726, 7, 17, 43),
  (728, 19, 37, 67),
  (730, 3, 11, 29),
  (732, 5, 13, 23),
  (734, 7, 43, 61),
  (736, 3, 17, 53),
  (738, 5, 11, 19),
  (740, 7, 13, 31)
]
private theorem c20_ok : ∀ v ∈ c20, rowOK v := by decide

private def c21 : List (ℕ × ℕ × ℕ × ℕ) := [
  (742, 3, 23, 41),
  (744, 5, 11, 17),
  (746, 3, 7, 13),
  (748, 5, 29, 47),
  (750, 7, 11, 17),
  (752, 13, 19, 43),
  (754, 3, 11, 53),
  (756, 5, 13, 17),
  (758, 7, 19, 31),
  (760, 3, 17, 41),
  (762, 5, 11, 19),
  (764, 3, 7, 13),
  (766, 5, 23, 47),
  (768, 7, 11, 17),
  (770, 13, 19, 31),
  (772, 3, 11, 29)
]
private theorem c21_ok : ∀ v ∈ c21, rowOK v := by decide

private def c22 : List (ℕ × ℕ × ℕ × ℕ) := [
  (774, 5, 13, 17),
  (776, 3, 7, 19),
  (778, 5, 17, 59),
  (780, 7, 11, 19),
  (782, 13, 31, 43),
  (784, 11, 23, 41),
  (786, 13, 17, 29),
  (788, 19, 31, 37),
  (790, 3, 17, 29),
  (792, 5, 19, 23),
  (794, 7, 37, 43),
  (796, 23, 53, 113),
  (798, 11, 29, 37),
  (800, 3, 13, 31),
  (802, 5, 29, 41),
  (804, 7, 17, 31)
]
private theorem c22_ok : ∀ v ∈ c22, rowOK v := by decide

private def c23 : List (ℕ × ℕ × ℕ × ℕ) := [
  (806, 19, 37, 67),
  (808, 11, 47, 89),
  (810, 13, 23, 37),
  (812, 3, 43, 61),
  (814, 3, 5, 17),
  (816, 5, 7, 19),
  (818, 7, 31, 61),
  (820, 11, 23, 47),
  (822, 11, 13, 53),
  (824, 3, 13, 37),
  (826, 3, 5, 17),
  (828, 5, 7, 17),
  (830, 3, 7, 19),
  (832, 3, 5, 11),
  (834, 5, 7, 11),
  (836, 7, 13, 67)
]
private theorem c23_ok : ∀ v ∈ c23, rowOK v := by decide

private def c24 : List (ℕ × ℕ × ℕ × ℕ) := [
  (838, 11, 17, 29),
  (840, 11, 13, 17),
  (842, 3, 13, 19),
  (844, 5, 17, 23),
  (846, 7, 17, 19),
  (848, 19, 37, 61),
  (850, 11, 23, 29),
  (852, 13, 23, 29),
  (854, 31, 43, 67),
  (856, 3, 17, 29),
  (858, 5, 19, 29),
  (860, 3, 7, 31),
  (862, 3, 5, 23),
  (864, 5, 7, 11),
  (866, 3, 7, 13),
  (868, 5, 11, 29)
]
private theorem c24_ok : ∀ v ∈ c24, rowOK v := by decide

private def c25 : List (ℕ × ℕ × ℕ × ℕ) := [
  (870, 7, 11, 13),
  (872, 13, 19, 43),
  (874, 11, 17, 47),
  (876, 13, 17, 19),
  (878, 19, 67, 109),
  (880, 3, 17, 23),
  (882, 5, 19, 23),
  (884, 3, 7, 31),
  (886, 3, 5, 23),
  (888, 5, 7, 11),
  (890, 3, 7, 13),
  (892, 5, 11, 29),
  (894, 7, 11, 13),
  (896, 13, 19, 37),
  (898, 11, 17, 41),
  (900, 13, 17, 19)
]
private theorem c25_ok : ∀ v ∈ c25, rowOK v := by decide

private def c26 : List (ℕ × ℕ × ℕ × ℕ) := [
  (902, 19, 43, 73),
  (904, 17, 23, 41),
  (906, 19, 23, 29),
  (908, 31, 79, 97),
  (910, 3, 23, 29),
  (912, 5, 29, 31),
  (914, 3, 7, 31),
  (916, 5, 29, 53),
  (918, 7, 11, 31),
  (920, 13, 37, 43),
  (922, 3, 11, 41),
  (924, 5, 13, 17),
  (926, 7, 19, 43),
  (928, 17, 41, 47),
  (930, 11, 19, 23),
  (932, 3, 13, 73)
]
private theorem c26_ok : ∀ v ∈ c26, rowOK v := by decide

private def c27 : List (ℕ × ℕ × ℕ × ℕ) := [
  (934, 5, 23, 47),
  (936, 7, 17, 29),
  (938, 19, 31, 61),
  (940, 3, 11, 29),
  (942, 5, 13, 23),
  (944, 3, 7, 37),
  (946, 5, 17, 59),
  (948, 7, 11, 19),
  (950, 3, 13, 31),
  (952, 5, 11, 23),
  (954, 7, 13, 17),
  (956, 3, 19, 37),
  (958, 5, 11, 17),
  (960, 7, 13, 19),
  (962, 43, 79, 103),
  (964, 11, 17, 23)
]
private theorem c27_ok : ∀ v ∈ c27, rowOK v := by decide

private def c28 : List (ℕ × ℕ × ℕ × ℕ) := [
  (966, 13, 19, 29),
  (968, 31, 61, 109),
  (970, 3, 17, 23),
  (972, 5, 19, 31),
  (974, 3, 7, 37),
  (976, 5, 23, 29),
  (978, 7, 11, 31),
  (980, 3, 13, 43),
  (982, 5, 11, 29),
  (984, 7, 13, 17),
  (986, 3, 19, 67),
  (988, 5, 11, 17),
  (990, 7, 13, 19),
  (992, 73, 109, 139),
  (994, 3, 11, 17),
  (996, 5, 13, 19)
]
private theorem c28_ok : ∀ v ∈ c28, rowOK v := by decide

private def c29 : List (ℕ × ℕ × ℕ × ℕ) := [
  (998, 7, 31, 61),
  (1000, 3, 17, 23),
  (1002, 5, 11, 19),
  (1004, 7, 13, 37),
  (1006, 23, 29, 53),
  (1008, 11, 17, 31),
  (1010, 13, 19, 43),
  (1012, 3, 29, 41),
  (1014, 5, 17, 23),
  (1016, 3, 7, 19),
  (1018, 5, 41, 47),
  (1020, 7, 11, 23),
  (1022, 3, 13, 31),
  (1024, 3, 5, 11),
  (1026, 5, 7, 13),
  (1028, 7, 19, 31)
]
private theorem c29_ok : ∀ v ∈ c29, rowOK v := by decide

private def c30 : List (ℕ × ℕ × ℕ × ℕ) := [
  (1030, 11, 17, 47),
  (1032, 11, 13, 19),
  (1034, 3, 13, 37),
  (1036, 3, 5, 17),
  (1038, 5, 7, 17),
  (1040, 7, 19, 31),
  (1042, 3, 11, 23),
  (1044, 5, 11, 13),
  (1046, 7, 13, 37),
  (1048, 17, 29, 71),
  (1050, 11, 17, 19),
  (1052, 3, 13, 19),
  (1054, 3, 5, 23),
  (1056, 5, 7, 17),
  (1058, 7, 19, 37),
  (1060, 11, 29, 41)
]
private theorem c30_ok : ∀ v ∈ c30, rowOK v := by decide

private def c31 : List (ℕ × ℕ × ℕ × ℕ) := [
  (1062, 11, 13, 23),
  (1064, 3, 13, 31),
  (1066, 3, 5, 17),
  (1068, 5, 7, 17),
  (1070, 7, 19, 31),
  (1072, 3, 11, 23),
  (1074, 5, 11, 13),
  (1076, 7, 13, 37),
  (1078, 17, 29, 47),
  (1080, 11, 17, 19),
  (1082, 13, 19, 31),
  (1084, 23, 53, 71),
  (1086, 17, 23, 37),
  (1088, 19, 37, 67),
  (1090, 3, 29, 41),
  (1092, 5, 23, 29)
]
private theorem c31_ok : ∀ v ∈ c31, rowOK v := by decide

private def c32 : List (ℕ × ℕ × ℕ × ℕ) := [
  (1094, 3, 7, 31),
  (1096, 3, 5, 47),
  (1098, 5, 7, 11),
  (1100, 3, 7, 13),
  (1102, 5, 11, 41),
  (1104, 7, 11, 13),
  (1106, 3, 13, 19),
  (1108, 5, 11, 17),
  (1110, 7, 13, 17),
  (1112, 3, 19, 43),
  (1114, 5, 11, 17),
  (1116, 7, 13, 19),
  (1118, 31, 67, 79),
  (1120, 3, 11, 17),
  (1122, 5, 13, 19),
  (1124, 7, 31, 37)
]
private theorem c32_ok : ∀ v ∈ c32, rowOK v := by decide

private def c33 : List (ℕ × ℕ × ℕ × ℕ) := [
  (1126, 3, 17, 23),
  (1128, 5, 11, 19),
  (1130, 7, 13, 37),
  (1132, 3, 23, 29),
  (1134, 5, 11, 17),
  (1136, 7, 13, 19),
  (1138, 29, 41, 47),
  (1140, 11, 17, 23),
  (1142, 13, 19, 73),
  (1144, 41, 47, 53),
  (1146, 17, 23, 29),
  (1148, 19, 31, 61),
  (1150, 41, 47, 53),
  (1152, 23, 29, 43),
  (1154, 3, 31, 37),
  (1156, 3, 5, 47)
]
private theorem c33_ok : ∀ v ∈ c33, rowOK v := by decide

private def c34 : List (ℕ × ℕ × ℕ × ℕ) := [
  (1158, 5, 7, 29),
  (1160, 7, 31, 37),
  (1162, 11, 53, 59),
  (1164, 11, 13, 41),
  (1166, 3, 13, 37),
  (1168, 5, 17, 59),
  (1170, 7, 17, 19),
  (1172, 19, 43, 79),
  (1174, 3, 11, 23),
  (1176, 5, 13, 23),
  (1178, 7, 61, 109),
  (1180, 17, 29, 71),
  (1182, 11, 19, 29),
  (1184, 3, 13, 31),
  (1186, 5, 23, 83),
  (1188, 7, 17, 37)
]
private theorem c34_ok : ∀ v ∈ c34, rowOK v := by decide

private def c35 : List (ℕ × ℕ × ℕ × ℕ) := [
  (1190, 3, 19, 37),
  (1192, 5, 11, 29),
  (1194, 7, 13, 23),
  (1196, 3, 43, 67),
  (1198, 5, 11, 17),
  (1200, 7, 13, 19),
  (1202, 31, 73, 79),
  (1204, 3, 11, 17),
  (1206, 5, 13, 19),
  (1208, 7, 37, 79),
  (1210, 17, 23, 29),
  (1212, 11, 19, 31),
  (1214, 13, 43, 61),
  (1216, 3, 23, 29),
  (1218, 5, 17, 31),
  (1220, 3, 7, 19)
]
private theorem c35_ok : ∀ v ∈ c35, rowOK v := by decide

private def c36 : List (ℕ × ℕ × ℕ × ℕ) := [
  (1222, 5, 29, 41),
  (1224, 7, 11, 23),
  (1226, 3, 13, 73),
  (1228, 5, 11, 41),
  (1230, 7, 13, 17),
  (1232, 3, 19, 31),
  (1234, 3, 5, 11),
  (1236, 5, 7, 13),
  (1238, 7, 37, 67),
  (1240, 3, 11, 17),
  (1242, 5, 11, 13),
  (1244, 7, 13, 31),
  (1246, 17, 23, 29),
  (1248, 11, 17, 19),
  (1250, 13, 19, 37),
  (1252, 3, 23, 29)
]
private theorem c36_ok : ∀ v ∈ c36, rowOK v := by decide

private def c37 : List (ℕ × ℕ × ℕ × ℕ) := [
  (1254, 5, 17, 23),
  (1256, 7, 19, 43),
  (1258, 29, 41, 71),
  (1260, 11, 23, 29),
  (1262, 3, 13, 31),
  (1264, 5, 41, 47),
  (1266, 7, 17, 29),
  (1268, 19, 31, 37),
  (1270, 11, 41, 47),
  (1272, 13, 23, 41),
  (1274, 37, 43, 61),
  (1276, 17, 47, 53),
  (1278, 19, 29, 41),
  (1280, 3, 31, 43),
  (1282, 3, 5, 23),
  (1284, 5, 7, 47)
]
private theorem c37_ok : ∀ v ∈ c37, rowOK v := by decide

private def c38 : List (ℕ × ℕ × ℕ × ℕ) := [
  (1286, 3, 7, 37),
  (1288, 5, 11, 29),
  (1290, 7, 11, 13),
  (1292, 3, 13, 43),
  (1294, 3, 5, 11),
  (1296, 5, 7, 13),
  (1298, 7, 19, 61),
  (1300, 3, 11, 17),
  (1302, 5, 11, 13),
  (1304, 3, 7, 13),
  (1306, 3, 5, 17),
  (1308, 5, 7, 11),
  (1310, 3, 7, 13),
  (1312, 5, 11, 23),
  (1314, 7, 11, 13),
  (1316, 13, 19, 37)
]
private theorem c38_ok : ∀ v ∈ c38, rowOK v := by decide

private def c39 : List (ℕ × ℕ × ℕ × ℕ) := [
  (1318, 11, 17, 29),
  (1320, 13, 17, 19),
  (1322, 3, 19, 31),
  (1324, 3, 5, 17),
  (1326, 5, 7, 19),
  (1328, 7, 31, 37),
  (1330, 3, 11, 23),
  (1332, 5, 11, 13),
  (1334, 7, 13, 31),
  (1336, 17, 29, 47),
  (1338, 11, 17, 19),
  (1340, 13, 19, 37),
  (1342, 23, 41, 53),
  (1344, 17, 23, 37),
  (1346, 19, 43, 67),
  (1348, 29, 41, 47)
]
private theorem c39_ok : ∀ v ∈ c39, rowOK v := by decide

private def c40 : List (ℕ × ℕ × ℕ × ℕ) := [
  (1350, 23, 29, 31),
  (1352, 31, 61, 73),
  (1354, 47, 53, 71),
  (1356, 29, 37, 53),
  (1358, 31, 37, 61),
  (1360, 41, 53, 59),
  (1362, 41, 43, 59),
  (1364, 3, 37, 43),
  (1366, 5, 47, 59),
  (1368, 7, 41, 47),
  (1370, 3, 43, 67),
  (1372, 5, 11, 53),
  (1374, 7, 13, 47),
  (1376, 3, 73, 79),
  (1378, 5, 11, 17),
  (1380, 7, 13, 19)
]
private theorem c40_ok : ∀ v ∈ c40, rowOK v := by decide

private def c41 : List (ℕ × ℕ × ℕ × ℕ) := [
  (1382, 61, 79, 103),
  (1384, 3, 11, 17),
  (1386, 5, 13, 19),
  (1388, 7, 61, 67),
  (1390, 17, 23, 29),
  (1392, 11, 19, 31),
  (1394, 13, 67, 73),
  (1396, 23, 29, 89),
  (1398, 17, 31, 37),
  (1400, 19, 73, 79),
  (1402, 3, 29, 41),
  (1404, 5, 23, 31),
  (1406, 7, 79, 103),
  (1408, 41, 47, 89),
  (1410, 11, 29, 37),
  (1412, 3, 13, 31)
]
private theorem c41_ok : ∀ v ∈ c41, rowOK v := by decide

private def c42 : List (ℕ × ℕ × ℕ × ℕ) := [
  (1414, 5, 41, 47),
  (1416, 7, 17, 43),
  (1418, 19, 37, 97),
  (1420, 11, 47, 53),
  (1422, 13, 23, 41),
  (1424, 43, 97, 103),
  (1426, 3, 17, 53),
  (1428, 5, 19, 29),
  (1430, 3, 7, 31),
  (1432, 3, 5, 23),
  (1434, 5, 7, 11),
  (1436, 3, 7, 13),
  (1438, 5, 11, 29),
  (1440, 7, 11, 13),
  (1442, 3, 13, 19),
  (1444, 5, 11, 17)
]
private theorem c42_ok : ∀ v ∈ c42, rowOK v := by decide

private def c43 : List (ℕ × ℕ × ℕ × ℕ) := [
  (1446, 7, 13, 17),
  (1448, 19, 67, 127),
  (1450, 3, 11, 17),
  (1452, 5, 13, 19),
  (1454, 3, 7, 31),
  (1456, 3, 5, 17),
  (1458, 5, 7, 11),
  (1460, 7, 13, 31),
  (1462, 3, 11, 23),
  (1464, 5, 11, 13),
  (1466, 7, 13, 19),
  (1468, 17, 29, 41),
  (1470, 11, 17, 19),
  (1472, 13, 19, 43),
  (1474, 3, 23, 41),
  (1476, 5, 17, 23)
]
private theorem c43_ok : ∀ v ∈ c43, rowOK v := by decide

private def c44 : List (ℕ × ℕ × ℕ × ℕ) := [
  (1478, 7, 19, 31),
  (1480, 29, 41, 47),
  (1482, 11, 23, 29),
  (1484, 3, 13, 31),
  (1486, 3, 5, 47),
  (1488, 5, 7, 17),
  (1490, 3, 7, 19),
  (1492, 3, 5, 11),
  (1494, 5, 7, 11),
  (1496, 3, 7, 13),
  (1498, 5, 11, 17),
  (1500, 7, 11, 13),
  (1502, 3, 13, 19),
  (1504, 5, 11, 17),
  (1506, 7, 13, 17),
  (1508, 19, 37, 61)
]
private theorem c44_ok : ∀ v ∈ c44, rowOK v := by decide

private def c45 : List (ℕ × ℕ × ℕ × ℕ) := [
  (1510, 11, 17, 23),
  (1512, 13, 19, 23),
  (1514, 3, 31, 43),
  (1516, 5, 17, 23),
  (1518, 7, 19, 29),
  (1520, 31, 37, 61),
  (1522, 11, 23, 29),
  (1524, 13, 31, 37),
  (1526, 3, 37, 43),
  (1528, 5, 17, 29),
  (1530, 7, 19, 31),
  (1532, 43, 61, 73),
  (1534, 3, 11, 23),
  (1536, 5, 13, 37),
  (1538, 7, 67, 79),
  (1540, 17, 29, 41)
]
private theorem c45_ok : ∀ v ∈ c45, rowOK v := by decide

private def c46 : List (ℕ × ℕ × ℕ × ℕ) := [
  (1542, 11, 19, 31),
  (1544, 13, 61, 73),
  (1546, 3, 23, 47),
  (1548, 5, 17, 37),
  (1550, 7, 19, 61),
  (1552, 3, 29, 41),
  (1554, 5, 11, 23),
  (1556, 3, 7, 13),
  (1558, 5, 47, 59),
  (1560, 7, 11, 17),
  (1562, 3, 13, 19),
  (1564, 5, 11, 41),
  (1566, 7, 13, 17),
  (1568, 19, 37, 79),
  (1570, 3, 11, 17),
  (1572, 5, 13, 19)
]
private theorem c46_ok : ∀ v ∈ c46, rowOK v := by decide

private def c47 : List (ℕ × ℕ × ℕ × ℕ) := [
  (1574, 3, 7, 31),
  (1576, 5, 17, 23),
  (1578, 7, 11, 19),
  (1580, 13, 31, 37),
  (1582, 3, 11, 23),
  (1584, 5, 13, 17),
  (1586, 3, 7, 19),
  (1588, 5, 17, 29),
  (1590, 7, 11, 19),
  (1592, 13, 43, 61),
  (1594, 11, 23, 41),
  (1596, 13, 17, 29),
  (1598, 19, 31, 67),
  (1600, 3, 17, 29),
  (1602, 5, 19, 23),
  (1604, 3, 7, 37)
]
private theorem c47_ok : ∀ v ∈ c47, rowOK v := by decide

private def c48 : List (ℕ × ℕ × ℕ × ℕ) := [
  (1606, 5, 23, 47),
  (1608, 7, 11, 29),
  (1610, 3, 13, 31),
  (1612, 3, 5, 11),
  (1614, 5, 7, 13),
  (1616, 3, 7, 19),
  (1618, 5, 11, 17),
  (1620, 7, 11, 13),
  (1622, 3, 13, 43),
  (1624, 3, 5, 11),
  (1626, 5, 7, 13),
  (1628, 7, 19, 31),
  (1630, 3, 11, 17),
  (1632, 5, 11, 13),
  (1634, 7, 13, 37),
  (1636, 17, 23, 29)
]
private theorem c48_ok : ∀ v ∈ c48, rowOK v := by decide

private def c49 : List (ℕ × ℕ × ℕ × ℕ) := [
  (1638, 11, 17, 19),
  (1640, 3, 13, 19),
  (1642, 5, 23, 29),
  (1644, 7, 17, 23),
  (1646, 19, 37, 67),
  (1648, 11, 29, 41),
  (1650, 13, 23, 29),
  (1652, 31, 43, 73),
  (1654, 17, 41, 47),
  (1656, 19, 29, 37),
  (1658, 31, 37, 61),
  (1660, 3, 23, 41),
  (1662, 5, 41, 43),
  (1664, 7, 37, 43),
  (1666, 3, 29, 47),
  (1668, 5, 11, 31)
]
private theorem c49_ok : ∀ v ∈ c49, rowOK v := by decide

private def c50 : List (ℕ × ℕ × ℕ × ℕ) := [
  (1670, 3, 7, 13),
  (1672, 3, 5, 53),
  (1674, 5, 7, 11),
  (1676, 7, 13, 19),
  (1678, 11, 41, 59),
  (1680, 11, 13, 17),
  (1682, 13, 19, 61),
  (1684, 17, 47, 71),
  (1686, 17, 19, 23),
  (1688, 19, 31, 61),
  (1690, 23, 53, 71),
  (1692, 23, 29, 71),
  (1694, 31, 37, 67),
  (1696, 3, 29, 59),
  (1698, 5, 29, 31),
  (1700, 3, 7, 31)
]
private theorem c50_ok : ∀ v ∈ c50, rowOK v := by decide

private def c51 : List (ℕ × ℕ × ℕ × ℕ) := [
  (1702, 3, 5, 83),
  (1704, 5, 7, 11),
  (1706, 7, 13, 37),
  (1708, 11, 41, 71),
  (1710, 11, 13, 17),
  (1712, 3, 13, 19),
  (1714, 5, 17, 47),
  (1716, 7, 17, 19),
  (1718, 19, 61, 97),
  (1720, 11, 23, 53),
  (1722, 13, 23, 29),
  (1724, 3, 31, 61),
  (1726, 3, 5, 17),
  (1728, 5, 7, 19),
  (1730, 7, 31, 37),
  (1732, 11, 23, 113)
]
private theorem c51_ok : ∀ v ∈ c51, rowOK v := by decide

private def c52 : List (ℕ × ℕ × ℕ × ℕ) := [
  (1734, 11, 13, 37),
  (1736, 3, 13, 37),
  (1738, 5, 17, 29),
  (1740, 7, 17, 19),
  (1742, 19, 43, 73),
  (1744, 3, 11, 23),
  (1746, 5, 13, 23),
  (1748, 7, 79, 127),
  (1750, 3, 17, 29),
  (1752, 5, 11, 19),
  (1754, 7, 13, 31),
  (1756, 3, 23, 47),
  (1758, 5, 11, 17),
  (1760, 7, 13, 19),
  (1762, 3, 29, 41),
  (1764, 5, 11, 17)
]
private theorem c52_ok : ∀ v ∈ c52, rowOK v := by decide

private def c53 : List (ℕ × ℕ × ℕ × ℕ) := [
  (1766, 7, 13, 19),
  (1768, 47, 59, 71),
  (1770, 11, 17, 23),
  (1772, 13, 19, 31),
  (1774, 41, 53, 107),
  (1776, 17, 23, 29),
  (1778, 19, 31, 37),
  (1780, 3, 47, 59),
  (1782, 5, 23, 29),
  (1784, 7, 31, 37),
  (1786, 3, 53, 89),
  (1788, 5, 11, 29),
  (1790, 3, 7, 13),
  (1792, 3, 5, 59),
  (1794, 5, 7, 11),
  (1796, 7, 13, 19)
]
private theorem c53_ok : ∀ v ∈ c53, rowOK v := by decide

private def c54 : List (ℕ × ℕ × ℕ × ℕ) := [
  (1798, 11, 89, 101),
  (1800, 11, 13, 17),
  (1802, 13, 19, 43),
  (1804, 3, 17, 71),
  (1806, 5, 17, 19),
  (1808, 7, 19, 31),
  (1810, 23, 89, 101),
  (1812, 11, 23, 29),
  (1814, 3, 13, 31),
  (1816, 5, 29, 83),
  (1818, 7, 17, 29),
  (1820, 19, 31, 37),
  (1822, 11, 89, 101),
  (1824, 13, 23, 37),
  (1826, 3, 37, 43),
  (1828, 5, 17, 41)
]
private theorem c54_ok : ∀ v ∈ c54, rowOK v := by decide

private def c55 : List (ℕ × ℕ × ℕ × ℕ) := [
  (1830, 7, 19, 29),
  (1832, 31, 43, 73),
  (1834, 3, 11, 23),
  (1836, 5, 13, 47),
  (1838, 7, 37, 61),
  (1840, 17, 29, 53),
  (1842, 11, 19, 31),
  (1844, 13, 43, 61),
  (1846, 23, 59, 113),
  (1848, 17, 37, 47),
  (1850, 3, 19, 61),
  (1852, 5, 29, 41),
  (1854, 7, 23, 31),
  (1856, 67, 73, 79),
  (1858, 11, 47, 71),
  (1860, 13, 29, 37)
]
private theorem c55_ok : ∀ v ∈ c55, rowOK v := by decide

private def c56 : List (ℕ × ℕ × ℕ × ℕ) := [
  (1862, 31, 61, 73),
  (1864, 3, 17, 41),
  (1866, 5, 19, 43),
  (1868, 7, 37, 67),
  (1870, 3, 23, 47),
  (1872, 5, 11, 41),
  (1874, 3, 7, 13),
  (1876, 3, 5, 29),
  (1878, 5, 7, 11),
  (1880, 3, 7, 13),
  (1882, 3, 5, 11),
  (1884, 5, 7, 11),
  (1886, 7, 13, 19),
  (1888, 11, 17, 41),
  (1890, 11, 13, 17),
  (1892, 3, 13, 19)
]
private theorem c56_ok : ∀ v ∈ c56, rowOK v := by decide

private def c57 : List (ℕ × ℕ × ℕ × ℕ) := [
  (1894, 5, 17, 23),
  (1896, 7, 17, 19),
  (1898, 19, 31, 37),
  (1900, 11, 23, 29),
  (1902, 13, 23, 29),
  (1904, 3, 31, 37),
  (1906, 5, 17, 29),
  (1908, 7, 19, 29),
  (1910, 3, 31, 37),
  (1912, 5, 11, 23),
  (1914, 7, 13, 37),
  (1916, 3, 37, 43),
  (1918, 5, 11, 17),
  (1920, 7, 13, 19),
  (1922, 43, 61, 139),
  (1924, 11, 17, 23)
]
private theorem c57_ok : ∀ v ∈ c57, rowOK v := by decide

private def c58 : List (ℕ × ℕ × ℕ × ℕ) := [
  (1926, 13, 19, 37),
  (1928, 61, 67, 97),
  (1930, 17, 23, 29),
  (1932, 19, 31, 43),
  (1934, 3, 61, 67),
  (1936, 3, 5, 23),
  (1938, 5, 7, 31),
  (1940, 7, 61, 67),
  (1942, 11, 29, 41),
  (1944, 11, 13, 31),
  (1946, 13, 67, 73),
  (1948, 17, 41, 47),
  (1950, 17, 19, 37),
  (1952, 3, 19, 73),
  (1954, 3, 5, 23),
  (1956, 5, 7, 23)
]
private theorem c58_ok : ∀ v ∈ c58, rowOK v := by decide

private def c59 : List (ℕ × ℕ × ℕ × ℕ) := [
  (1958, 7, 79, 97),
  (1960, 11, 29, 47),
  (1962, 11, 13, 29),
  (1964, 13, 31, 97),
  (1966, 17, 53, 59),
  (1968, 17, 19, 37),
  (1970, 19, 37, 97),
  (1972, 23, 41, 59),
  (1974, 23, 41, 43),
  (1976, 3, 43, 97),
  (1978, 5, 29, 47),
  (1980, 7, 29, 31),
  (1982, 3, 31, 103),
  (1984, 5, 11, 53),
  (1986, 7, 13, 37),
  (1988, 37, 109, 127)
]
private theorem c59_ok : ∀ v ∈ c59, rowOK v := by decide

private def c60 : List (ℕ × ℕ × ℕ × ℕ) := [
  (1990, 3, 11, 17),
  (1992, 5, 13, 19),
  (1994, 7, 43, 61),
  (1996, 3, 17, 23),
  (1998, 5, 11, 19),
  (2000, 3, 7, 13)
]
private theorem c60_ok : ∀ v ∈ c60, rowOK v := by decide

private theorem append_ok {a b : List (ℕ × ℕ × ℕ × ℕ)}
    (ha : ∀ v ∈ a, rowOK v) (hb : ∀ v ∈ b, rowOK v) :
    ∀ v ∈ a ++ b, rowOK v := by
  intro v hv
  rcases List.mem_append.mp hv with hv | hv
  · exact ha v hv
  · exact hb v hv

private def g0 : List (ℕ × ℕ × ℕ × ℕ) := c0 ++ c1
private theorem g0_ok : ∀ v ∈ g0, rowOK v := append_ok c0_ok c1_ok

private def g1 : List (ℕ × ℕ × ℕ × ℕ) := c2 ++ c3
private theorem g1_ok : ∀ v ∈ g1, rowOK v := append_ok c2_ok c3_ok

private def g2 : List (ℕ × ℕ × ℕ × ℕ) := c4 ++ c5
private theorem g2_ok : ∀ v ∈ g2, rowOK v := append_ok c4_ok c5_ok

private def g3 : List (ℕ × ℕ × ℕ × ℕ) := c6 ++ c7
private theorem g3_ok : ∀ v ∈ g3, rowOK v := append_ok c6_ok c7_ok

private def g4 : List (ℕ × ℕ × ℕ × ℕ) := c8 ++ c9
private theorem g4_ok : ∀ v ∈ g4, rowOK v := append_ok c8_ok c9_ok

private def g5 : List (ℕ × ℕ × ℕ × ℕ) := c10 ++ c11
private theorem g5_ok : ∀ v ∈ g5, rowOK v := append_ok c10_ok c11_ok

private def g6 : List (ℕ × ℕ × ℕ × ℕ) := c12 ++ c13
private theorem g6_ok : ∀ v ∈ g6, rowOK v := append_ok c12_ok c13_ok

private def g7 : List (ℕ × ℕ × ℕ × ℕ) := c14 ++ c15
private theorem g7_ok : ∀ v ∈ g7, rowOK v := append_ok c14_ok c15_ok

private def g8 : List (ℕ × ℕ × ℕ × ℕ) := c16 ++ c17
private theorem g8_ok : ∀ v ∈ g8, rowOK v := append_ok c16_ok c17_ok

private def g9 : List (ℕ × ℕ × ℕ × ℕ) := c18 ++ c19
private theorem g9_ok : ∀ v ∈ g9, rowOK v := append_ok c18_ok c19_ok

private def g10 : List (ℕ × ℕ × ℕ × ℕ) := c20 ++ c21
private theorem g10_ok : ∀ v ∈ g10, rowOK v := append_ok c20_ok c21_ok

private def g11 : List (ℕ × ℕ × ℕ × ℕ) := c22 ++ c23
private theorem g11_ok : ∀ v ∈ g11, rowOK v := append_ok c22_ok c23_ok

private def g12 : List (ℕ × ℕ × ℕ × ℕ) := c24 ++ c25
private theorem g12_ok : ∀ v ∈ g12, rowOK v := append_ok c24_ok c25_ok

private def g13 : List (ℕ × ℕ × ℕ × ℕ) := c26 ++ c27
private theorem g13_ok : ∀ v ∈ g13, rowOK v := append_ok c26_ok c27_ok

private def g14 : List (ℕ × ℕ × ℕ × ℕ) := c28 ++ c29
private theorem g14_ok : ∀ v ∈ g14, rowOK v := append_ok c28_ok c29_ok

private def g15 : List (ℕ × ℕ × ℕ × ℕ) := c30 ++ c31
private theorem g15_ok : ∀ v ∈ g15, rowOK v := append_ok c30_ok c31_ok

private def g16 : List (ℕ × ℕ × ℕ × ℕ) := c32 ++ c33
private theorem g16_ok : ∀ v ∈ g16, rowOK v := append_ok c32_ok c33_ok

private def g17 : List (ℕ × ℕ × ℕ × ℕ) := c34 ++ c35
private theorem g17_ok : ∀ v ∈ g17, rowOK v := append_ok c34_ok c35_ok

private def g18 : List (ℕ × ℕ × ℕ × ℕ) := c36 ++ c37
private theorem g18_ok : ∀ v ∈ g18, rowOK v := append_ok c36_ok c37_ok

private def g19 : List (ℕ × ℕ × ℕ × ℕ) := c38 ++ c39
private theorem g19_ok : ∀ v ∈ g19, rowOK v := append_ok c38_ok c39_ok

private def g20 : List (ℕ × ℕ × ℕ × ℕ) := c40 ++ c41
private theorem g20_ok : ∀ v ∈ g20, rowOK v := append_ok c40_ok c41_ok

private def g21 : List (ℕ × ℕ × ℕ × ℕ) := c42 ++ c43
private theorem g21_ok : ∀ v ∈ g21, rowOK v := append_ok c42_ok c43_ok

private def g22 : List (ℕ × ℕ × ℕ × ℕ) := c44 ++ c45
private theorem g22_ok : ∀ v ∈ g22, rowOK v := append_ok c44_ok c45_ok

private def g23 : List (ℕ × ℕ × ℕ × ℕ) := c46 ++ c47
private theorem g23_ok : ∀ v ∈ g23, rowOK v := append_ok c46_ok c47_ok

private def g24 : List (ℕ × ℕ × ℕ × ℕ) := c48 ++ c49
private theorem g24_ok : ∀ v ∈ g24, rowOK v := append_ok c48_ok c49_ok

private def g25 : List (ℕ × ℕ × ℕ × ℕ) := c50 ++ c51
private theorem g25_ok : ∀ v ∈ g25, rowOK v := append_ok c50_ok c51_ok

private def g26 : List (ℕ × ℕ × ℕ × ℕ) := c52 ++ c53
private theorem g26_ok : ∀ v ∈ g26, rowOK v := append_ok c52_ok c53_ok

private def g27 : List (ℕ × ℕ × ℕ × ℕ) := c54 ++ c55
private theorem g27_ok : ∀ v ∈ g27, rowOK v := append_ok c54_ok c55_ok

private def g28 : List (ℕ × ℕ × ℕ × ℕ) := c56 ++ c57
private theorem g28_ok : ∀ v ∈ g28, rowOK v := append_ok c56_ok c57_ok

private def g29 : List (ℕ × ℕ × ℕ × ℕ) := c58 ++ c59
private theorem g29_ok : ∀ v ∈ g29, rowOK v := append_ok c58_ok c59_ok

private def g30 : List (ℕ × ℕ × ℕ × ℕ) := g0 ++ g1
private theorem g30_ok : ∀ v ∈ g30, rowOK v := append_ok g0_ok g1_ok

private def g31 : List (ℕ × ℕ × ℕ × ℕ) := g2 ++ g3
private theorem g31_ok : ∀ v ∈ g31, rowOK v := append_ok g2_ok g3_ok

private def g32 : List (ℕ × ℕ × ℕ × ℕ) := g4 ++ g5
private theorem g32_ok : ∀ v ∈ g32, rowOK v := append_ok g4_ok g5_ok

private def g33 : List (ℕ × ℕ × ℕ × ℕ) := g6 ++ g7
private theorem g33_ok : ∀ v ∈ g33, rowOK v := append_ok g6_ok g7_ok

private def g34 : List (ℕ × ℕ × ℕ × ℕ) := g8 ++ g9
private theorem g34_ok : ∀ v ∈ g34, rowOK v := append_ok g8_ok g9_ok

private def g35 : List (ℕ × ℕ × ℕ × ℕ) := g10 ++ g11
private theorem g35_ok : ∀ v ∈ g35, rowOK v := append_ok g10_ok g11_ok

private def g36 : List (ℕ × ℕ × ℕ × ℕ) := g12 ++ g13
private theorem g36_ok : ∀ v ∈ g36, rowOK v := append_ok g12_ok g13_ok

private def g37 : List (ℕ × ℕ × ℕ × ℕ) := g14 ++ g15
private theorem g37_ok : ∀ v ∈ g37, rowOK v := append_ok g14_ok g15_ok

private def g38 : List (ℕ × ℕ × ℕ × ℕ) := g16 ++ g17
private theorem g38_ok : ∀ v ∈ g38, rowOK v := append_ok g16_ok g17_ok

private def g39 : List (ℕ × ℕ × ℕ × ℕ) := g18 ++ g19
private theorem g39_ok : ∀ v ∈ g39, rowOK v := append_ok g18_ok g19_ok

private def g40 : List (ℕ × ℕ × ℕ × ℕ) := g20 ++ g21
private theorem g40_ok : ∀ v ∈ g40, rowOK v := append_ok g20_ok g21_ok

private def g41 : List (ℕ × ℕ × ℕ × ℕ) := g22 ++ g23
private theorem g41_ok : ∀ v ∈ g41, rowOK v := append_ok g22_ok g23_ok

private def g42 : List (ℕ × ℕ × ℕ × ℕ) := g24 ++ g25
private theorem g42_ok : ∀ v ∈ g42, rowOK v := append_ok g24_ok g25_ok

private def g43 : List (ℕ × ℕ × ℕ × ℕ) := g26 ++ g27
private theorem g43_ok : ∀ v ∈ g43, rowOK v := append_ok g26_ok g27_ok

private def g44 : List (ℕ × ℕ × ℕ × ℕ) := g28 ++ g29
private theorem g44_ok : ∀ v ∈ g44, rowOK v := append_ok g28_ok g29_ok

private def g45 : List (ℕ × ℕ × ℕ × ℕ) := g30 ++ g31
private theorem g45_ok : ∀ v ∈ g45, rowOK v := append_ok g30_ok g31_ok

private def g46 : List (ℕ × ℕ × ℕ × ℕ) := g32 ++ g33
private theorem g46_ok : ∀ v ∈ g46, rowOK v := append_ok g32_ok g33_ok

private def g47 : List (ℕ × ℕ × ℕ × ℕ) := g34 ++ g35
private theorem g47_ok : ∀ v ∈ g47, rowOK v := append_ok g34_ok g35_ok

private def g48 : List (ℕ × ℕ × ℕ × ℕ) := g36 ++ g37
private theorem g48_ok : ∀ v ∈ g48, rowOK v := append_ok g36_ok g37_ok

private def g49 : List (ℕ × ℕ × ℕ × ℕ) := g38 ++ g39
private theorem g49_ok : ∀ v ∈ g49, rowOK v := append_ok g38_ok g39_ok

private def g50 : List (ℕ × ℕ × ℕ × ℕ) := g40 ++ g41
private theorem g50_ok : ∀ v ∈ g50, rowOK v := append_ok g40_ok g41_ok

private def g51 : List (ℕ × ℕ × ℕ × ℕ) := g42 ++ g43
private theorem g51_ok : ∀ v ∈ g51, rowOK v := append_ok g42_ok g43_ok

private def g52 : List (ℕ × ℕ × ℕ × ℕ) := g44 ++ c60
private theorem g52_ok : ∀ v ∈ g52, rowOK v := append_ok g44_ok c60_ok

private def g53 : List (ℕ × ℕ × ℕ × ℕ) := g45 ++ g46
private theorem g53_ok : ∀ v ∈ g53, rowOK v := append_ok g45_ok g46_ok

private def g54 : List (ℕ × ℕ × ℕ × ℕ) := g47 ++ g48
private theorem g54_ok : ∀ v ∈ g54, rowOK v := append_ok g47_ok g48_ok

private def g55 : List (ℕ × ℕ × ℕ × ℕ) := g49 ++ g50
private theorem g55_ok : ∀ v ∈ g55, rowOK v := append_ok g49_ok g50_ok

private def g56 : List (ℕ × ℕ × ℕ × ℕ) := g51 ++ g52
private theorem g56_ok : ∀ v ∈ g56, rowOK v := append_ok g51_ok g52_ok

private def g57 : List (ℕ × ℕ × ℕ × ℕ) := g53 ++ g54
private theorem g57_ok : ∀ v ∈ g57, rowOK v := append_ok g53_ok g54_ok

private def g58 : List (ℕ × ℕ × ℕ × ℕ) := g55 ++ g56
private theorem g58_ok : ∀ v ∈ g58, rowOK v := append_ok g55_ok g56_ok

private def g59 : List (ℕ × ℕ × ℕ × ℕ) := g57 ++ g58
private theorem g59_ok : ∀ v ∈ g59, rowOK v := append_ok g57_ok g58_ok

private abbrev rows := g59
private theorem rows_ok : ∀ v ∈ rows, rowOK v := g59_ok

set_option maxRecDepth 50000 in
set_option maxHeartbeats 40000000 in
private theorem indices : rows.map Prod.fst = (List.range 966).map (fun i => 70 + 2*i) := by decide

private theorem pair_mem {n p : ℕ} (h : pairOK n p) :
    p ∈ (Finset.range (n+1)).filter
      (fun p => p.Prime ∧ Odd p ∧ (n-p).Prime ∧ Odd (n-p) ∧ p ≤ n-p) := by
  obtain ⟨hn, hle, ho, ho', hp, hq⟩ := h
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨by omega, trial_sound hp (by omega), Nat.odd_iff.mpr ho,
    trial_sound hq (by omega), Nat.odd_iff.mpr ho', hle⟩

private theorem three {n : ℕ} (v : ℕ × ℕ × ℕ × ℕ)
    (hn : v.1 = n) (h : rowOK v) : 3 ≤ numPartitions n := by
  obtain ⟨hpq, hqr, hp, hq, hr⟩ := h
  subst n
  have hs : ({v.2.1, v.2.2.1, v.2.2.2} : Finset ℕ) ⊆
      (Finset.range (v.1+1)).filter
        (fun p => p.Prime ∧ Odd p ∧ (v.1-p).Prime ∧ Odd (v.1-p) ∧ p ≤ v.1-p) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact pair_mem hp
    · exact pair_mem hq
    · exact pair_mem hr
  have hc : ({v.2.1, v.2.2.1, v.2.2.2} : Finset ℕ).card = 3 := by
    simp [ne_of_lt hpq, ne_of_lt hqr, ne_of_lt (lt_trans hpq hqr)]
  change 3 ≤ ((Finset.range (v.1+1)).filter _).card
  rw [← hc]
  exact Finset.card_le_card hs

private theorem window (n : ℕ) (he : Even n) (hlo : 68 < n) (hhi : n ≤ 2000) :
    3 ≤ numPartitions n := by
  obtain ⟨k, hk⟩ := he
  have hi : (n - 70) / 2 < 966 := by omega
  have hm : n ∈ rows.map Prod.fst := by
    rw [indices]
    exact List.mem_map.mpr ⟨(n-70)/2, List.mem_range.mpr hi, by omega⟩
  obtain ⟨v, hv, hvn⟩ := List.mem_map.mp hm
  exact three v hvn (rows_ok v hv)

end A084562Proof

theorem OMA.solution : OMA.R_oeis_a084562_R2.H1 := by
  intro n he hn hc
  by_contra h
  have := A084562Proof.window n he (by omega) hn
  omega
