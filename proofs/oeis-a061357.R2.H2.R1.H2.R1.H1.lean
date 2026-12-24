import OMAReductions.R_oeis_a061357_R2_H2_R1_H2_R1
import Mathlib
namespace A061357Cert
instance : Inhabited {r : ℕ // r.Prime} := ⟨⟨2, by decide⟩⟩
private def p0 : {r : ℕ // r.Prime} := ⟨15887, by norm_num⟩
private def p1 : {r : ℕ // r.Prime} := ⟨15937, by norm_num⟩
private def p2 : {r : ℕ // r.Prime} := ⟨16033, by norm_num⟩
private def p3 : {r : ℕ // r.Prime} := ⟨16057, by norm_num⟩
private def p4 : {r : ℕ // r.Prime} := ⟨16063, by norm_num⟩
private def p5 : {r : ℕ // r.Prime} := ⟨16067, by norm_num⟩
private def p6 : {r : ℕ // r.Prime} := ⟨16069, by norm_num⟩
private def p7 : {r : ℕ // r.Prime} := ⟨16073, by norm_num⟩
private def p8 : {r : ℕ // r.Prime} := ⟨16087, by norm_num⟩
private def p9 : {r : ℕ // r.Prime} := ⟨16091, by norm_num⟩
private def p10 : {r : ℕ // r.Prime} := ⟨16097, by norm_num⟩
private def p11 : {r : ℕ // r.Prime} := ⟨16103, by norm_num⟩
private def p12 : {r : ℕ // r.Prime} := ⟨16111, by norm_num⟩
private def p13 : {r : ℕ // r.Prime} := ⟨16127, by norm_num⟩
private def p14 : {r : ℕ // r.Prime} := ⟨16139, by norm_num⟩
private def p15 : {r : ℕ // r.Prime} := ⟨16141, by norm_num⟩
private def p16 : {r : ℕ // r.Prime} := ⟨16183, by norm_num⟩
private def p17 : {r : ℕ // r.Prime} := ⟨16187, by norm_num⟩
private def p18 : {r : ℕ // r.Prime} := ⟨16189, by norm_num⟩
private def p19 : {r : ℕ // r.Prime} := ⟨16193, by norm_num⟩
private def p20 : {r : ℕ // r.Prime} := ⟨16217, by norm_num⟩
private def p21 : {r : ℕ // r.Prime} := ⟨16223, by norm_num⟩
private def p22 : {r : ℕ // r.Prime} := ⟨16229, by norm_num⟩
private def p23 : {r : ℕ // r.Prime} := ⟨16231, by norm_num⟩
private def p24 : {r : ℕ // r.Prime} := ⟨16249, by norm_num⟩
private def p25 : {r : ℕ // r.Prime} := ⟨16253, by norm_num⟩
private def p26 : {r : ℕ // r.Prime} := ⟨16267, by norm_num⟩
private def p27 : {r : ℕ // r.Prime} := ⟨16273, by norm_num⟩
private def p28 : {r : ℕ // r.Prime} := ⟨16301, by norm_num⟩
private def p29 : {r : ℕ // r.Prime} := ⟨16319, by norm_num⟩
private def p30 : {r : ℕ // r.Prime} := ⟨16333, by norm_num⟩
private def p31 : {r : ℕ // r.Prime} := ⟨16339, by norm_num⟩
private def p32 : {r : ℕ // r.Prime} := ⟨16349, by norm_num⟩
private def p33 : {r : ℕ // r.Prime} := ⟨16361, by norm_num⟩
private def p34 : {r : ℕ // r.Prime} := ⟨16363, by norm_num⟩
private def p35 : {r : ℕ // r.Prime} := ⟨16369, by norm_num⟩
private def p36 : {r : ℕ // r.Prime} := ⟨16381, by norm_num⟩
private def p37 : {r : ℕ // r.Prime} := ⟨16411, by norm_num⟩
private def p38 : {r : ℕ // r.Prime} := ⟨16417, by norm_num⟩
private def p39 : {r : ℕ // r.Prime} := ⟨16421, by norm_num⟩
private def p40 : {r : ℕ // r.Prime} := ⟨16427, by norm_num⟩
private def p41 : {r : ℕ // r.Prime} := ⟨16433, by norm_num⟩
private def p42 : {r : ℕ // r.Prime} := ⟨16447, by norm_num⟩
private def p43 : {r : ℕ // r.Prime} := ⟨16451, by norm_num⟩
private def p44 : {r : ℕ // r.Prime} := ⟨16453, by norm_num⟩
private def p45 : {r : ℕ // r.Prime} := ⟨16477, by norm_num⟩
private def p46 : {r : ℕ // r.Prime} := ⟨16481, by norm_num⟩
private def p47 : {r : ℕ // r.Prime} := ⟨16487, by norm_num⟩
private def p48 : {r : ℕ // r.Prime} := ⟨16493, by norm_num⟩
private def p49 : {r : ℕ // r.Prime} := ⟨16519, by norm_num⟩
private def p50 : {r : ℕ // r.Prime} := ⟨16529, by norm_num⟩
private def p51 : {r : ℕ // r.Prime} := ⟨16547, by norm_num⟩
private def p52 : {r : ℕ // r.Prime} := ⟨16553, by norm_num⟩
private def p53 : {r : ℕ // r.Prime} := ⟨16561, by norm_num⟩
private def p54 : {r : ℕ // r.Prime} := ⟨16573, by norm_num⟩
private def p55 : {r : ℕ // r.Prime} := ⟨16603, by norm_num⟩
private def p56 : {r : ℕ // r.Prime} := ⟨16607, by norm_num⟩
private def p57 : {r : ℕ // r.Prime} := ⟨16631, by norm_num⟩
private def p58 : {r : ℕ // r.Prime} := ⟨16651, by norm_num⟩
def table : List (ℕ × {r : ℕ // r.Prime} × {r : ℕ // r.Prime}) := [
  (78, p7, p22),
  (41, p12, p19),
  (96, p3, p24),
  (63, p9, p20),
  (28, p13, p16),
  (93, p4, p24),
  (30, p13, p17),
  (31, p13, p18),
  (72, p8, p23),
  (33, p13, p19),
  (22, p14, p16),
  (21, p15, p16),
  (24, p14, p17),
  (23, p15, p17),
  (24, p15, p18),
  (27, p14, p19),
  (26, p15, p19),
  (81, p8, p24),
  (282, p0, p43),
  (59, p12, p22),
  (60, p12, p23),
  (45, p13, p20),
  (76, p10, p24),
  (237, p1, p37),
  (48, p13, p21),
  (73, p11, p24),
  (90, p8, p26),
  (39, p14, p20),
  (38, p15, p20),
  (69, p12, p24),
  (42, p14, p21),
  (41, p15, p21),
  (150, p2, p30),
  (45, p14, p22),
  (2, p16, p17),
  (3, p16, p18),
  (114, p7, p28),
  (1, p17, p18),
  (78, p12, p26),
  (3, p17, p19),
  (2, p18, p19),
  (81, p12, p27),
  (126, p5, p29),
  (55, p14, p24),
  (54, p15, p24),
  (57, p14, p25),
  (56, p15, p25),
  (135, p4, p30),
  (102, p10, p28),
  (17, p16, p20),
  (132, p6, p30),
  (15, p17, p20),
  (14, p18, p20),
  (63, p15, p26),
  (12, p19, p20),
  (17, p18, p21),
  (24, p16, p23),
  (15, p19, p21),
  (20, p18, p22),
  (21, p18, p23),
  (18, p19, p22),
  (19, p19, p23),
  (126, p8, p31),
  (87, p13, p28),
  (104, p12, p29),
  (33, p16, p24),
  (144, p7, p33),
  (31, p17, p24),
  (30, p18, p24),
  (3, p20, p21),
  (28, p19, p24),
  (111, p12, p30),
  (6, p20, p22),
  (7, p20, p23),
  (42, p16, p26),
  (3, p21, p22),
  (4, p21, p23),
  (39, p18, p26),
  (90, p14, p29),
  (1, p22, p23),
  (42, p18, p27),
  (129, p11, p33),
  (16, p20, p24),
  (147, p8, p36),
  (18, p20, p25),
  (13, p21, p24),
  (96, p15, p30),
  (15, p21, p25),
  (10, p22, p24),
  (9, p23, p24),
  (12, p22, p25),
  (11, p23, p25),
  (174, p6, p38),
  (57, p17, p28),
  (22, p21, p26),
  (135, p12, p36),
  (54, p19, p28),
  (19, p22, p26),
  (18, p23, p26),
  (111, p14, p33),
  (2, p24, p25),
  (21, p23, p27),
  (66, p17, p29),
  (65, p18, p29),
  (114, p15, p35),
  (63, p19, p29),
  (154, p11, p37),
  (9, p24, p26),
  (42, p20, p28),
  (7, p25, p26),
  (12, p24, p27),
  (39, p21, p28),
  (10, p25, p27),
  (75, p18, p31),
  (36, p22, p28),
  (35, p23, p28),
  (180, p8, p42),
  (51, p20, p29),
  (80, p18, p32),
  (3, p26, p27),
  (48, p21, p29),
  (89, p16, p33),
  (90, p16, p34),
  (45, p22, p29),
  (26, p24, p28),
  (87, p18, p34),
  (24, p25, p28),
  (55, p21, p30),
  (90, p18, p35),
  (141, p14, p39),
  (52, p22, p30),
  (51, p23, p30),
  (66, p20, p32),
  (17, p26, p28),
  (54, p23, p31),
  (33, p25, p29),
  (14, p27, p28),
  (231, p3, p49),
  (60, p22, p32),
  (59, p23, p32),
  (42, p24, p30),
  (69, p21, p33),
  (26, p26, p29),
  (45, p24, p31),
  (66, p22, p33),
  (23, p27, p29),
  (66, p23, p34),
  (195, p11, p48),
  (50, p24, p32),
  (33, p26, p30),
  (48, p25, p32),
  (79, p21, p36),
  (30, p27, p30),
  (117, p17, p39),
  (56, p24, p33),
  (33, p27, p31),
  (54, p25, p33),
  (41, p26, p32),
  (60, p24, p35),
  (9, p28, p29),
  (38, p27, p32),
  (249, p4, p53),
  (120, p19, p41),
  (47, p26, p33),
  (48, p26, p34),
  (177, p14, p48),
  (16, p28, p30),
  (45, p27, p34),
  (102, p20, p39),
  (19, p28, p31),
  (48, p27, p35),
  (99, p21, p39),
  (94, p22, p38),
  (57, p26, p36),
  (24, p28, p32),
  (7, p29, p30),
  (54, p27, p36),
  (99, p22, p40),
  (10, p29, p31),
  (81, p24, p37),
  (30, p28, p33),
  (31, p28, p34),
  (84, p24, p38),
  (15, p29, p32),
  (34, p28, p35),
  (3, p30, p31),
  (84, p25, p39),
  (89, p24, p40),
  (72, p26, p37),
  (21, p29, p33),
  (8, p30, p32),
  (69, p27, p37),
  (90, p25, p41),
  (5, p31, p32),
  (72, p27, p38),
  (207, p14, p52),
  (14, p30, p33),
  (15, p30, p34),
  (132, p20, p46),
  (11, p31, p33),
  (12, p31, p34),
  (99, p25, p43),
  (80, p27, p41),
  (15, p31, p35),
  (6, p32, p33),
  (7, p32, p34),
  (24, p30, p36),
  (129, p22, p47),
  (10, p32, p35),
  (21, p31, p36),
  (60, p28, p39),
  (1, p33, p34),
  (90, p27, p44),
  (63, p28, p40),
  (4, p33, p35),
  (3, p34, p35),
  (66, p28, p41),
  (49, p29, p38),
  (282, p8, p58),
  (51, p29, p39),
  (10, p33, p36),
  (9, p34, p36),
  (54, p29, p40),
  (73, p28, p42),
  (6, p35, p36),
  (57, p29, p41),
  (44, p30, p39),
  (39, p31, p38),
  (150, p22, p50),
  (31, p32, p37),
  (192, p18, p54),
  (165, p20, p51),
  (34, p32, p38),
  (135, p24, p49),
  (36, p32, p39),
  (25, p33, p37),
  (24, p34, p37),
  (39, p32, p40),
  (28, p33, p38),
  (21, p35, p37),
  (30, p33, p39),
  (29, p34, p39),
  (24, p35, p38),
  (33, p33, p40),
  (26, p35, p39),
  (15, p36, p37),
  (36, p33, p41),
  (29, p35, p40),
  (18, p36, p38),
  (51, p32, p43),
  (20, p36, p39),
  (171, p23, p54),
  (84, p29, p47),
  (23, p36, p40),
  (42, p34, p42),
  (45, p33, p43),
  (26, p36, p41),
  (39, p35, p42),
  (222, p17, p57),
  (41, p35, p43),
  (42, p35, p44),
  (195, p20, p56),
  (64, p32, p45),
  (3, p37, p38),
  (66, p32, p46),
  (5, p37, p39),
  (36, p36, p44),
  (69, p32, p47),
  (2, p38, p39),
  (57, p34, p45),
  (60, p33, p46),
  (5, p38, p40),
  (54, p35, p45),
  (3, p39, p40),
  (8, p38, p41),
  (93, p30, p49),
  (6, p39, p41),
  (59, p35, p47),
  (18, p37, p42),
  (3, p40, p41),
  (20, p37, p43),
  (15, p38, p42),
  (114, p29, p51),
  (13, p39, p42),
  (18, p38, p44),
  (15, p39, p43),
  (10, p40, p42),
  (165, p27, p55),
  (12, p40, p43),
  (7, p41, p42),
  (78, p34, p49),
  (9, p41, p43),
  (10, p41, p44),
  (33, p37, p45),
  (84, p33, p50),
  (35, p37, p46),
  (30, p38, p45),
  (99, p32, p51),
  (2, p42, p43),
  (3, p42, p44)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
theorem checked : ∀ i : Fin 300,
    let t := table[i.val]!
    0 < t.1 ∧ t.1 < 16151 + i.val ∧
    16151 + i.val - t.1 = t.2.1.val ∧ 16151 + i.val + t.1 = t.2.2.val := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 10000000 in
theorem solution : OMA.R_oeis_a061357_R2_H2_R1_H2_R1.H1 := by
  intro n hn hu _
  have hi : n - 16151 < 300 := by omega
  let i : Fin 300 := ⟨n - 16151, hi⟩
  have he : 16151 + i.val = n := by dsimp [i]; omega
  obtain ⟨hk, hl, hs, ha⟩ := checked i
  refine ⟨(table[i.val]!).1, hk, he ▸ hl, ?_, ?_⟩
  · rw [← he, hs]; exact (table[i.val]!).2.1.property
  · rw [← he, ha]; exact (table[i.val]!).2.2.property
end A061357Cert
theorem OMA.solution : OMA.R_oeis_a061357_R2_H2_R1_H2_R1.H1 := A061357Cert.solution
