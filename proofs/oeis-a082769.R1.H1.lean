import OMAReductions.R_oeis_a082769_R1

-- Step oeis-a082769.R1.H1: hypothesis H1 of reduction oeis-a082769.R1
-- Credit: @mkahugu
-- H1 := ∀ m : ℕ, m < 1000 → InA082768 m → ∃ p : ℕ, p.Prime ∧ IsPalindrome p ∧ BeginsWith p m
-- Each kernel check is wrapped in its own `PLift` definition so that the checks elaborate one
-- after another (this chunking trick is due to @Genbox, from
-- proofs/OeisA111291.colton_conjecture.R1.H1.lean).

/-!
Proof strategy: for each of the 444 values `m < 1000` in A082768 we list a witness `(m, p, k)`
where `p` is a palindromic prime with `p / 10 ^ k = m` (the smallest such `p`, found offline).
Primality is checked by trial division by 2 and by odd numbers `d` with `d * d ≤ p`, which is
sound by `Nat.minFac_sq_le_self`. Palindromicity is checked with `Nat.digits` directly.
All checks run in the kernel via `decide +kernel`.
-/

open OMA.S_oeis_a082769

namespace OMA.A082769H1

/-- `noDiv p d f` is `true` when no `e` with `d ≤ e`, `e ≡ d (mod 2)` and `e * e ≤ p` divides
`p`, as established within `f` steps of size 2 (it is `false` if the fuel runs out). -/
def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | d, f + 1 => if p < d * d then true else (p % d != 0 && noDiv p (d + 2) f)

theorem noDiv_sound (p : ℕ) : ∀ f d, noDiv p d f = true →
    ∀ e, d ≤ e → e % 2 = d % 2 → e * e ≤ p → p % e ≠ 0 := by
  intro f
  induction f with
  | zero => intro d h; simp [noDiv] at h
  | succ f ih =>
    intro d h e hde hpar hep
    simp only [noDiv] at h
    split_ifs at h with hlt
    · have : d * d ≤ e * e := Nat.mul_le_mul hde hde
      omega
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rcases Nat.eq_or_lt_of_le hde with rfl | hlt'
      · exact h.1
      · exact ih (d + 2) h.2 e (by omega) (by omega) hep

/-- Boolean primality test by trial division. -/
def primeB (p : ℕ) : Bool :=
  p == 2 || (3 ≤ p && p % 2 != 0 && noDiv p 3 p)

theorem primeB_sound (p : ℕ) (h : primeB p = true) : p.Prime := by
  simp only [primeB, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq,
    bne_iff_ne, ne_eq] at h
  rcases h with rfl | ⟨⟨h3, hodd⟩, hnd⟩
  · exact Nat.prime_two
  by_contra hnp
  have hq := Nat.minFac_prime (show p ≠ 1 by omega)
  have hsq := Nat.minFac_sq_le_self (show 0 < p by omega) hnp
  have hdvd := Nat.minFac_dvd p
  have h2 := hq.two_le
  set q := Nat.minFac p
  have hqodd : q % 2 = 1 := by
    rcases Nat.even_or_odd q with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact absurd (Nat.mod_eq_zero_of_dvd (dvd_trans ⟨r, by omega⟩ hdvd)) hodd
    · omega
  exact noDiv_sound p p 3 hnd q (by omega) (by omega) (by nlinarith) (Nat.mod_eq_zero_of_dvd hdvd)

/-- Boolean palindrome test, equivalent to `IsPalindrome`. -/
def palB (n : ℕ) : Bool := (Nat.digits 10 n).reverse == Nat.digits 10 n

theorem palB_sound (n : ℕ) (h : palB n = true) : IsPalindrome n := by
  simpa [palB, IsPalindrome] using h

/-- The check of one witness `(m, p, k)`. -/
def ok (t : ℕ × ℕ × ℕ) : Bool :=
  primeB t.2.1 && palB t.2.1 && t.2.1 / 10 ^ t.2.2 == t.1

theorem ok_sound (t : ℕ × ℕ × ℕ) (h : ok t = true) :
    ∃ p : ℕ, p.Prime ∧ IsPalindrome p ∧ BeginsWith p t.1 := by
  simp only [ok, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨t.2.1, primeB_sound _ h.1.1, palB_sound _ h.1.2, ⟨t.2.2, h.2⟩⟩

/-- Witnesses `(m, p, k)`, part 0. -/
def w0 : List (ℕ × ℕ × ℕ) := [
  (1, 11, 1), (3, 3, 0), (7, 7, 0), (9, 919, 2), (10, 101, 1), (11, 11, 0),
  (12, 12421, 3), (13, 131, 1), (14, 14341, 3), (15, 151, 1), (16, 16061, 3), (17, 17471, 3),
  (18, 181, 1), (19, 191, 1), (30, 30103, 3), (31, 313, 1), (32, 32323, 3), (33, 33533, 3),
  (34, 34543, 3), (35, 353, 1), (36, 36263, 3), (37, 373, 1), (38, 383, 1), (39, 39293, 3),
  (70, 70207, 3), (71, 71317, 3), (72, 727, 1), (73, 73037, 3), (74, 74047, 3), (75, 757, 1),
  (76, 76367, 3), (77, 77377, 3), (78, 787, 1), (79, 797, 1), (90, 90709, 3), (91, 919, 1),
  (92, 929, 1), (93, 93139, 3), (94, 94049, 3), (95, 95959, 3), (96, 96269, 3), (97, 97379, 3),
  (98, 98389, 3), (99, 9902099, 5), (100, 1003001, 4), (101, 101, 0), (102, 1022201, 4), (103, 10301, 2),
  (104, 1043401, 4), (105, 10501, 2), (106, 10601, 2), (107, 1074701, 4), (108, 1082801, 4), (109, 1092901, 4),
  (110, 110111011, 6), (111, 1114111, 4), (112, 1120211, 4), (113, 11311, 2), (114, 11411, 2), (115, 1150511, 4),
  (116, 1160611, 4), (117, 1175711, 4), (118, 1180811, 4), (119, 1190911, 4), (120, 1201021, 4), (121, 1212121, 4),
  (122, 1221221, 4), (123, 1235321, 4), (124, 12421, 2), (125, 1250521, 4), (126, 1262621, 4), (127, 12721, 2),
  (128, 12821, 2), (129, 129080921, 6), (130, 1300031, 4), (131, 131, 0), (132, 1327231, 4), (133, 13331, 2),
  (134, 1343431, 4), (135, 135010531, 6), (136, 1360631, 4), (137, 1371731, 4), (138, 13831, 2), (139, 13931, 2),
  (140, 1407041, 4), (141, 1411141, 4), (142, 1422241, 4), (143, 14341, 2), (144, 1444441, 4), (145, 1452541, 4),
  (146, 1461641, 4), (147, 14741, 2), (148, 1486841, 4), (149, 1490941, 4), (150, 1508051, 4), (151, 151, 0),
  (152, 1520251, 4), (153, 1532351, 4), (154, 15451, 2), (155, 15551, 2), (156, 1565651, 4), (157, 1572751, 4),
  (158, 1580851, 4), (159, 1594951, 4), (160, 16061, 2), (161, 1611161, 4), (162, 1628261, 4), (163, 16361, 2),
  (164, 1640461, 4), (165, 16561, 2), (166, 16661, 2), (167, 1670761, 4), (168, 1684861, 4), (169, 1695961, 4),
  (170, 1703071, 4), (171, 1712171, 4), (172, 172060271, 6), (173, 1730371, 4), (174, 17471, 2), (175, 1755571, 4),
  (176, 1761671, 4), (177, 1777771, 4), (178, 178101871, 6)]

set_option maxHeartbeats 0 in
/-- Kernel check of the witnesses in `w0`. -/
def c0 : PLift (w0.all ok = true) := ⟨by decide +kernel⟩

/-- Witnesses `(m, p, k)`, part 1. -/
def w1 : List (ℕ × ℕ × ℕ) := [
  (179, 17971, 2), (180, 1802081, 4), (181, 181, 0), (182, 1820281, 4), (183, 1831381, 4), (184, 18481, 2),
  (185, 1851581, 4), (186, 1865681, 4), (187, 1876781, 4), (188, 1880881, 4), (189, 1895981, 4), (190, 1903091, 4),
  (191, 191, 0), (192, 1924291, 4), (193, 19391, 2), (194, 1941491, 4), (195, 1951591, 4), (196, 1963691, 4),
  (197, 1970791, 4), (198, 19891, 2), (199, 19991, 2), (300, 3001003, 4), (301, 30103, 2), (302, 30203, 2),
  (303, 303050303, 6), (304, 30403, 2), (305, 305090503, 6), (306, 3064603, 4), (307, 30703, 2), (308, 30803, 2),
  (309, 3091903, 4), (310, 31013, 2), (311, 311262113, 6), (312, 3127213, 4), (313, 313, 0), (314, 3140413, 4),
  (315, 31513, 2), (316, 3160613, 4), (317, 317060713, 6), (318, 3181813, 4), (319, 3193913, 4), (320, 320060023, 6)]

set_option maxHeartbeats 0 in
/-- Kernel check of the witnesses in `w1`. -/
def c1 : PLift (w1.all ok = true) := ⟨by decide +kernel⟩

/-- Witnesses `(m, p, k)`, part 2. -/
def w2 : List (ℕ × ℕ × ℕ) := [
  (321, 3211123, 4), (322, 3222223, 4), (323, 32323, 2), (324, 32423, 2), (325, 3252523, 4), (326, 3260623, 4),
  (327, 3272723, 4), (328, 3283823, 4), (329, 3291923, 4), (330, 3304033, 4), (331, 3310133, 4), (332, 3321233, 4),
  (333, 3331333, 4), (334, 3343433, 4), (335, 33533, 2), (336, 3362633, 4), (337, 337000733, 6), (338, 3380833, 4),
  (339, 3391933, 4), (340, 3400043, 4), (341, 3411143, 4), (342, 3424243, 4), (343, 3439343, 4), (344, 3441443, 4),
  (345, 34543, 2), (346, 3460643, 4), (347, 3470743, 4), (348, 34843, 2), (349, 349050943, 6), (350, 35053, 2),
  (351, 35153, 2), (352, 3528253, 4), (353, 353, 0), (354, 3541453, 4), (355, 3553553, 4), (356, 3563653, 4),
  (357, 35753, 2), (358, 3586853, 4), (359, 3590953, 4), (360, 3601063, 4), (361, 3618163, 4), (362, 36263, 2),
  (363, 3635363, 4), (364, 3643463, 4), (365, 36563, 2), (366, 366040663, 6), (367, 3670763, 4), (368, 3680863, 4)]

set_option maxHeartbeats 0 in
/-- Kernel check of the witnesses in `w2`. -/
def c2 : PLift (w2.all ok = true) := ⟨by decide +kernel⟩

/-- Witnesses `(m, p, k)`, part 3. -/
def w3 : List (ℕ × ℕ × ℕ) := [
  (369, 3698963, 4), (370, 3708073, 4), (371, 3716173, 4), (372, 37273, 2), (373, 373, 0), (374, 3743473, 4),
  (375, 37573, 2), (376, 3762673, 4), (377, 3773773, 4), (378, 3781873, 4), (379, 3792973, 4), (380, 38083, 2),
  (381, 38183, 2), (382, 3826283, 4), (383, 383, 0), (384, 3842483, 4), (385, 3853583, 4), (386, 3863683, 4),
  (387, 38783, 2), (388, 388111883, 6), (389, 3893983, 4), (390, 390050093, 6), (391, 3913193, 4), (392, 39293, 2),
  (393, 3931393, 4), (394, 3942493, 4), (395, 395202593, 6), (396, 3964693, 4), (397, 3970793, 4), (398, 3983893, 4),
  (399, 3991993, 4), (700, 700020007, 6)]

set_option maxHeartbeats 0 in
/-- Kernel check of the witnesses in `w3`. -/
def c3 : PLift (w3.all ok = true) := ⟨by decide +kernel⟩

/-- Witnesses `(m, p, k)`, part 4. -/
def w4 : List (ℕ × ℕ × ℕ) := [
  (701, 7014107, 4), (702, 70207, 2), (703, 7035307, 4), (704, 7041407, 4), (705, 70507, 2), (706, 70607, 2),
  (707, 7073707, 4), (708, 7082807, 4), (709, 7093907, 4), (710, 7100017, 4), (711, 7114117, 4), (712, 7129217, 4),
  (713, 71317, 2), (714, 7141417, 4), (715, 7155517, 4), (716, 716040617, 6), (717, 7177717, 4), (718, 718000817, 6),
  (719, 71917, 2), (720, 720080027, 6), (721, 7215127, 4), (722, 72227, 2), (723, 723020327, 6)]

set_option maxHeartbeats 0 in
/-- Kernel check of the witnesses in `w4`. -/
def c4 : PLift (w4.all ok = true) := ⟨by decide +kernel⟩

/-- Witnesses `(m, p, k)`, part 5. -/
def w5 : List (ℕ × ℕ × ℕ) := [
  (724, 7246427, 4), (725, 7250527, 4), (726, 7261627, 4), (727, 727, 0), (728, 728030827, 6), (729, 7291927, 4),
  (730, 73037, 2), (731, 7310137, 4), (732, 73237, 2), (733, 733050337, 6), (734, 7347437, 4), (735, 7352537, 4),
  (736, 73637, 2), (737, 737171737, 6), (738, 7381837, 4), (739, 7392937, 4), (740, 74047, 2), (741, 7415147, 4),
  (742, 742101247, 6)]

set_option maxHeartbeats 0 in
/-- Kernel check of the witnesses in `w5`. -/
def c5 : PLift (w5.all ok = true) := ⟨by decide +kernel⟩

/-- Witnesses `(m, p, k)`, part 6. -/
def w6 : List (ℕ × ℕ × ℕ) := [
  (743, 7434347, 4), (744, 744020447, 6), (745, 7452547, 4), (746, 7461647, 4), (747, 74747, 2), (748, 7485847, 4),
  (749, 7493947, 4), (750, 7507057, 4), (751, 7518157, 4), (752, 7521257, 4), (753, 753080357, 6), (754, 7540457, 4),
  (755, 75557, 2), (756, 7562657, 4), (757, 757, 0), (758, 7586857, 4), (759, 7592957, 4), (760, 7600067, 4),
  (761, 7611167, 4), (762, 7622267, 4), (763, 76367, 2), (764, 7644467, 4), (765, 7654567, 4), (766, 76667, 2),
  (767, 7674767, 4), (768, 7681867, 4), (769, 7690967, 4), (770, 770141077, 6)]

set_option maxHeartbeats 0 in
/-- Kernel check of the witnesses in `w6`. -/
def c6 : PLift (w6.all ok = true) := ⟨by decide +kernel⟩

/-- Witnesses `(m, p, k)`, part 7. -/
def w7 : List (ℕ × ℕ × ℕ) := [
  (771, 7715177, 4), (772, 7722277, 4), (773, 77377, 2), (774, 77477, 2), (775, 7750577, 4), (776, 7764677, 4),
  (777, 7772777, 4), (778, 7782877, 4), (779, 77977, 2), (780, 7807087, 4), (781, 7819187, 4), (782, 7820287, 4),
  (783, 7831387, 4), (784, 78487, 2), (785, 7850587, 4), (786, 7865687, 4), (787, 787, 0), (788, 78887, 2),
  (789, 7891987, 4), (790, 790000097, 6), (791, 7913197, 4), (792, 792020297, 6), (793, 79397, 2), (794, 7941497, 4),
  (795, 7957597, 4), (796, 79697, 2), (797, 797, 0), (798, 7984897, 4), (799, 79997, 2), (900, 9002009, 4),
  (901, 9015109, 4), (902, 9024209, 4), (903, 9037309, 4), (904, 9042409, 4)]

set_option maxHeartbeats 0 in
/-- Kernel check of the witnesses in `w7`. -/
def c7 : PLift (w7.all ok = true) := ⟨by decide +kernel⟩

/-- Witnesses `(m, p, k)`, part 8. -/
def w8 : List (ℕ × ℕ × ℕ) := [
  (905, 905030509, 6), (906, 9067609, 4), (907, 90709, 2), (908, 908000809, 6), (909, 9091909, 4), (910, 91019, 2),
  (911, 9110119, 4), (912, 9127219, 4), (913, 9136319, 4), (914, 9149419, 4), (915, 915010519, 6), (916, 9169619, 4),
  (917, 9173719, 4), (918, 9185819, 4), (919, 919, 0), (920, 9200029, 4)]

set_option maxHeartbeats 0 in
/-- Kernel check of the witnesses in `w8`. -/
def c8 : PLift (w8.all ok = true) := ⟨by decide +kernel⟩

/-- Witnesses `(m, p, k)`, part 9. -/
def w9 : List (ℕ × ℕ × ℕ) := [
  (921, 9212129, 4), (922, 9222229, 4), (923, 9230329, 4), (924, 924020429, 6), (925, 9255529, 4), (926, 9269629, 4),
  (927, 9271729, 4), (928, 9280829, 4), (929, 929, 0), (930, 930383039, 6), (931, 93139, 2), (932, 93239, 2),
  (933, 9332339, 4), (934, 934090439, 6), (935, 9351539, 4), (936, 936020639, 6)]

set_option maxHeartbeats 0 in
/-- Kernel check of the witnesses in `w9`. -/
def c9 : PLift (w9.all ok = true) := ⟨by decide +kernel⟩

/-- Witnesses `(m, p, k)`, part 10. -/
def w10 : List (ℕ × ℕ × ℕ) := [
  (937, 93739, 2), (938, 9384839, 4), (939, 9397939, 4), (940, 94049, 2), (941, 9414149, 4), (942, 942131249, 6),
  (943, 94349, 2), (944, 9440449, 4), (945, 9451549, 4), (946, 94649, 2), (947, 9470749, 4), (948, 94849, 2),
  (949, 94949, 2), (950, 9504059, 4), (951, 9514159, 4), (952, 9526259, 4), (953, 953030359, 6), (954, 9547459, 4),
  (955, 9556559, 4), (956, 9561659, 4), (957, 9577759, 4), (958, 9583859, 4), (959, 95959, 2), (960, 9601069, 4),
  (961, 9610169, 4), (962, 96269, 2), (963, 9632369, 4), (964, 96469, 2), (965, 9650569, 4), (966, 966020669, 6)]

set_option maxHeartbeats 0 in
/-- Kernel check of the witnesses in `w10`. -/
def c10 : PLift (w10.all ok = true) := ⟨by decide +kernel⟩

/-- Witnesses `(m, p, k)`, part 11. -/
def w11 : List (ℕ × ℕ × ℕ) := [
  (967, 96769, 2), (968, 9686869, 4), (969, 969010969, 6), (970, 9700079, 4), (971, 9711179, 4), (972, 9724279, 4),
  (973, 97379, 2), (974, 9743479, 4), (975, 97579, 2), (976, 9762679, 4), (977, 9770779, 4), (978, 97879, 2),
  (979, 9795979, 4), (980, 9801089, 4), (981, 9817189, 4), (982, 9820289, 4), (983, 98389, 2), (984, 9845489, 4),
  (985, 9852589, 4), (986, 98689, 2), (987, 9871789, 4), (988, 9888889, 4), (989, 9896989, 4), (990, 9902099, 4),
  (991, 9916199, 4), (992, 9921299, 4), (993, 9931399, 4), (994, 994020499, 6)]

set_option maxHeartbeats 0 in
/-- Kernel check of the witnesses in `w11`. -/
def c11 : PLift (w11.all ok = true) := ⟨by decide +kernel⟩

/-- Witnesses `(m, p, k)`, part 12. -/
def w12 : List (ℕ × ℕ × ℕ) := [
  (995, 9957599, 4), (996, 9965699, 4), (997, 9978799, 4), (998, 9980899, 4), (999, 999070999, 6)]

set_option maxHeartbeats 0 in
/-- Kernel check of the witnesses in `w12`. -/
def c12 : PLift (w12.all ok = true) := ⟨by decide +kernel⟩

/-- All witnesses. -/
def W : List (ℕ × ℕ × ℕ) := w0 ++ w1 ++ w2 ++ w3 ++ w4 ++ w5 ++ w6 ++ w7 ++ w8 ++ w9 ++ w10 ++ w11 ++ w12

theorem W_ok : W.all ok = true := by
  simp only [W, List.all_append, c0.down, c1.down, c2.down, c3.down, c4.down, c5.down, c6.down, c7.down, c8.down, c9.down, c10.down, c11.down, c12.down, Bool.and_self]

/-- `d` is one of the leading digits 1, 3, 7, 9. -/
def isD (d : ℕ) : Bool := d == 1 || d == 3 || d == 7 || d == 9

/-- For `m < 1000`: `m` begins with 1, 3, 7 or 9. -/
def lead (m : ℕ) : Bool := isD m || isD (m / 10) || isD (m / 100)

theorem lead_of (m : ℕ) (hm : m < 1000) (h : InA082768 m) : lead m = true := by
  obtain ⟨d, hd, k, hk⟩ := h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  have hk3 : k < 3 := by
    by_contra hge
    have h1 : 10 ^ 3 ≤ 10 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : m / 10 ^ k = 0 := Nat.div_eq_of_lt (by omega)
    omega
  rcases hd with rfl | rfl | rfl | rfl <;> interval_cases k <;> simp_all [lead, isD]

set_option maxHeartbeats 0 in
/-- Every `m < 1000` beginning with 1, 3, 7 or 9 occurs as the first entry of a witness. -/
def cover : PLift ((List.range 1000).all (fun m => !lead m || (W.map Prod.fst).contains m) = true) :=
  ⟨by decide +kernel⟩

end OMA.A082769H1

open OMA.A082769H1 in
theorem OMA.solution : OMA.R_oeis_a082769_R1.H1 := by
  intro m hm hA
  have hc := List.all_eq_true.mp cover.down m (List.mem_range.mpr hm)
  simp only [lead_of m hm hA, Bool.not_true, Bool.false_or, List.contains_iff_mem, List.mem_map] at hc
  obtain ⟨t, ht, rfl⟩ := hc
  exact ok_sound t (List.all_eq_true.mp W_ok t ht)
