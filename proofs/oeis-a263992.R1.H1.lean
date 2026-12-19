import OMAReductions.R_oeis_a263992_R1

/-!
# Square and totient representations through ten thousand
Credit: @Oceanswave

Euler's identity for totients of products gives φ(z²) = z φ(z). It
bounds the solution set and permits a small table of shifts. Each
eligible pair (y,z) shifts a square mask, and two different shifts
with the same target give distinct ordered triples.
-/
namespace TotientSquares
open OMA.S_oeis_a263992

abbrev Tuple := ℕ × ℕ × ℕ
def reps (n : ℕ) : Set Tuple := {t | P n t.1 t.2.1 t.2.2}

lemma phi_square {z : ℕ} (hz : 0 < z) : Nat.totient (z^2) = z * Nat.totient z := by
  have h := Nat.totient_gcd_mul_totient_mul z z
  rw [Nat.gcd_self,← pow_two] at h
  have hp := Nat.totient_pos.mpr hz
  apply Nat.eq_of_mul_eq_mul_left hp
  simpa [mul_assoc,mul_left_comm,mul_comm] using h

lemma finite_reps (n : ℕ) : (reps n).Finite := by
  apply (Set.finite_Iic ((n,n,n) : Tuple)).subset
  rintro ⟨x,y,z⟩ ⟨hz,he,_⟩
  change x ≤ n ∧ y ≤ n ∧ z ≤ n
  dsimp at hz he
  rw [phi_square hz] at he
  have h₁ := Nat.le_self_pow (n := 2) (by decide) x
  have h₂ := Nat.le_self_pow (n := 2) (by decide) y
  have h₃ : z ≤ z * Nat.totient z := Nat.le_mul_of_pos_right _ (Nat.totient_pos.mpr hz)
  omega

def positions : List ℕ → ℕ
  | [] => 0
  | k :: ks => (1 <<< k) ||| positions ks

lemma position_mem {xs : List ℕ} {n : ℕ} (h : (positions xs).testBit n = true) : n ∈ xs := by
  induction xs with
  | nil => simp [positions] at h
  | cons k ks ih =>
    simp only [positions,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
      decide_eq_true_eq,Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    rcases h with ⟨_,_⟩ | ht
    · exact List.mem_cons.mpr (Or.inl (by omega))
    · exact List.mem_cons_of_mem _ (ih ht)




def squares : ℕ := 0x10000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000010000000000000000000000000000000000000000000002000000000000000000000000000000000000000000001000000000000000000000000000000000000000000002000000000000000000000000000000000000000000010000000000000000000000000000000000000000000200000000000000000000000000000000000000000010000000000000000000000000000000000000000002000000000000000000000000000000000000000001000000000000000000000000000000000000000002000000000000000000000000000000000000000010000000000000000000000000000000000000000200000000000000000000000000000000000000010000000000000000000000000000000000000002000000000000000000000000000000000000001000000000000000000000000000000000000002000000000000000000000000000000000000010000000000000000000000000000000000000200000000000000000000000000000000000010000000000000000000000000000000000002000000000000000000000000000000000001000000000000000000000000000000000002000000000000000000000000000000000010000000000000000000000000000000000200000000000000000000000000000000010000000000000000000000000000000002000000000000000000000000000000001000000000000000000000000000000002000000000000000000000000000000010000000000000000000000000000000200000000000000000000000000000010000000000000000000000000000002000000000000000000000000000001000000000000000000000000000002000000000000000000000000000010000000000000000000000000000200000000000000000000000000010000000000000000000000000002000000000000000000000000001000000000000000000000000002000000000000000000000000010000000000000000000000000200000000000000000000000010000000000000000000000002000000000000000000000001000000000000000000000002000000000000000000000010000000000000000000000200000000000000000000010000000000000000000002000000000000000000001000000000000000000002000000000000000000010000000000000000000200000000000000000010000000000000000002000000000000000001000000000000000002000000000000000010000000000000000200000000000000010000000000000002000000000000001000000000000002000000000000010000000000000200000000000010000000000002000000000001000000000002000000000010000000000200000000010000000002000000001000000002000000010000000200000010000002000001000002000010000200010002001002010213

set_option maxRecDepth 2048 in
lemma squares_checked : squares = positions ((List.range 101).map (fun x : ℕ => x^2)) := by
  decide +kernel

def offset (i : ℕ) := 2*(i%72)^2+(i/72)*Nat.totient (i/72)
def eligible (i : ℕ) := decide (0 < i / 72 ∧ ((i%72+1).Prime ∨ (i/72+1).Prime))
def label (i : ℕ) := if eligible i then squares <<< offset i else 0
def assemble (i x : ℕ) : Tuple := (x,i%72,i/72)
def index (t : Tuple) := t.2.1+72*t.2.2
lemma recover (i x : ℕ) : index (assemble i x) = i := by
  simp [index,assemble,Nat.mod_add_div]
lemma witness {n i : ℕ} (hb : (label i).testBit n = true) :
    ∃ x, assemble i x ∈ reps n := by
  by_cases ok : eligible i
  · have hh : 0 < i / 72 ∧ ((i%72+1).Prime ∨ (i/72+1).Prime) := of_decide_eq_true ok
    simp only [label,ok,if_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
      decide_eq_true_eq] at hb
    obtain ⟨x,_,hx⟩ := List.mem_map.mp (position_mem (squares_checked ▸ hb.2))
    obtain ⟨hz,hp⟩ : 0 < i / 72 ∧ ((i%72+1).Prime ∨ (i/72+1).Prime) := hh
    refine ⟨x,hz,?_,hp⟩
    change x^2+2*(i%72)^2+Nat.totient ((i/72)^2)=n
    rw [phi_square hz]
    dsimp [offset] at hx hb
    omega
  · simp [label,ok] at hb

def hits {α : Type*} (bits : α → ℕ) : List α → ℕ × ℕ
  | [] => (0,0)
  | x::xs =>
    let rest := hits bits xs
    (bits x ||| rest.1, (bits x &&& rest.1) ||| rest.2)

lemma single {α : Type*} (bits : α → ℕ) (xs : List α) (n : ℕ)
    (h : (hits bits xs).1.testBit n = true) : ∃ x ∈ xs, (bits x).testBit n = true := by
  induction xs with
  | nil => simp [hits] at h
  | cons x xs ih =>
    simp only [hits,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with hx|ht
    · exact ⟨x,List.mem_cons_self,hx⟩
    · obtain ⟨y,hy,hb⟩ := ih ht
      exact ⟨y,List.mem_cons_of_mem _ hy,hb⟩

lemma double_hit {α : Type*} (bits : α → ℕ) (xs : List α) (n : ℕ) (hd : xs.Nodup)
    (h : (hits bits xs).2.testBit n = true) :
    ∃ x ∈ xs, ∃ y ∈ xs, x ≠ y ∧ (bits x).testBit n = true ∧ (bits y).testBit n = true := by
  induction xs with
  | nil => simp [hits] at h
  | cons x xs ih =>
    obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp hd
    simp only [hits,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true] at h
    rcases h with ⟨hx,ht⟩|h₂
    · obtain ⟨y,hy,hb⟩ := single bits xs n ht
      exact ⟨x,List.mem_cons_self,y,List.mem_cons_of_mem _ hy,fun eq => fresh (eq ▸ hy),hx,hb⟩
    · obtain ⟨y,hy,z,hz,ne,by',bz⟩ := ih distinct h₂
      exact ⟨y,List.mem_cons_of_mem _ hy,z,List.mem_cons_of_mem _ hz,ne,by',bz⟩




def labels : List ℕ := [72, 73, 74, 75, 76, 77, 80, 144, 147, 153, 217, 220, 798, 79, 82, 83,
  157, 297, 445, 649, 1593, 2020, 154, 304, 586, 301, 1165, 1314, 1806, 449, 451, 1596,
  582, 733, 885, 1890, 145, 168, 738, 802, 746, 3315, 96, 522, 1320, 436, 736, 1081,
  1234, 309, 440, 234, 871, 1012, 1180, 2618, 814, 3106, 100, 167, 447, 1756, 291, 366,
  1175, 2526, 232, 1618, 1810, 294, 1613, 218, 1082, 3048, 5063, 721, 3335, 3400, 3478, 3818,
  146, 376, 1678, 3338, 3961, 506, 1240, 3313, 1310, 4476, 226, 182, 292, 1329, 4558, 362,
  1108, 1601, 432, 652, 293, 724, 2035, 2752, 3323, 796, 2628, 4187, 438, 1126, 2637, 402,
  743, 327, 437, 1172, 2464, 149, 2922, 3327, 177, 439, 2194, 152, 867, 3640, 3826, 2909,
  4254, 295, 1296, 1524, 4258, 794, 2460, 6076, 222, 907, 3820, 5070, 326, 435, 3333, 442,
  1343, 747, 755, 870, 1084, 1326, 4252, 336, 6923, 694, 2104, 148, 820, 1014, 7068, 684,
  1729, 872, 1157, 1628, 3174, 4492, 510, 3067, 443, 725, 1345, 2928, 4110, 4200, 378, 4250,
  1585, 2189, 2860, 3750, 3057, 3319, 4420, 3324, 341, 1018, 1552, 5800, 5860, 8353, 727, 728,
  937, 726, 3817, 6796, 150, 290, 905, 3337, 3978, 6774, 654, 730, 4209, 5694, 6646, 869,
  151, 276, 318, 664, 1456, 2377, 155, 335, 2350, 3325, 5274, 5978, 1159, 1181, 1225, 1588,
  2128, 2604, 3112, 4132, 4554, 4842, 1956, 4394, 406, 2641, 3036, 740, 749, 1599, 5838, 8506,
  808, 1348, 3676, 7942, 9089, 448, 4365, 2454, 3363, 6339, 184, 1514, 1882, 4722, 757, 758,
  1617, 2394, 6957, 185, 441, 910, 1156, 1344, 3329, 4799, 228, 370, 580, 1205, 4588, 299,
  514, 1254, 1587, 3856, 5374, 1185, 1380, 1984, 2290, 4221, 456, 474, 676, 1816, 2388, 4767,
  105, 606, 773, 3132, 6424, 458, 1184, 361, 1631, 2924, 3262, 3366, 3406, 156, 344, 706,
  946, 1260, 1908, 2017, 2754, 2958, 5868, 162, 3862, 4146, 175, 244, 311, 741, 1980, 3186,
  4288, 78, 477, 873, 1605, 1764, 2380, 3136, 3320, 4755, 7661, 484, 3142, 3321, 4201, 972,
  1276, 1590, 1786, 1858, 3038, 4186, 6718, 7239, 332, 1716, 323, 948, 1284, 1336, 1962, 2004,
  2649, 3339, 5992, 9079, 1351, 1476, 2163, 2820, 2974, 5260, 169, 190, 444, 876, 1050, 1304,
  1744, 2019, 2029, 2089, 6156, 7633, 9361, 97, 258, 666, 1160, 2031, 2090, 2919, 3356, 101,
  452, 877, 1066, 1360, 1852, 2134, 3154, 3904, 4276, 4546, 6004, 186, 256, 282, 307, 469,
  734, 1331, 1518, 1603, 1914, 2490, 2722, 3078, 3972, 328, 418, 700, 927, 1305, 1708, 2045,
  2187, 2214, 2478, 3126, 3317, 3375, 4372, 9658, 317, 450, 913, 1226, 2066, 2254, 2660, 3071,
  3390, 3622, 4237, 8500, 94, 313, 1938, 2386, 2470, 3055, 3098, 3341, 4220, 4681, 7606, 11669,
  246, 305, 330, 372, 468, 708, 879, 1202, 1542, 1629, 3063, 4108, 4294, 4410, 102, 135,
  163, 181, 296, 303, 382, 455, 534, 832, 1171, 1196, 1221, 1378, 1650, 2024, 2061, 2224,
  2238, 3674, 3798, 4618, 6426, 8508, 104, 111, 238, 298, 464, 737, 899, 924, 925, 1312,
  1325, 1408, 1420, 1607, 1801, 2166, 2169, 2883, 3357, 4434, 6372, 6697, 9649, 87, 176, 306,
  482, 940, 1002, 1311, 1333, 1404, 1608, 1623, 1640, 1647, 1660, 2028, 2067, 2077, 2110, 2665,
  2836, 2931, 3102, 3355, 3442, 4762, 81, 91, 98, 158, 203, 212, 262, 300, 316, 433,
  434, 488, 678, 752, 756, 881, 891, 982, 1228, 1319, 1321, 1372, 1946, 2181, 2201, 4300]
def exceptions : List ℕ := [0,1,6,7,22,3447]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
lemma certificate : labels.Nodup ∧
    ((hits label labels).1 ||| positions [0]) % (1 <<< 10001) = (1 <<< 10001)-1 ∧
    ((hits label labels).2 ||| positions exceptions) % (1 <<< 10001) = (1 <<< 10001)-1 := by
  decide +kernel
lemma extract {b n size : ℕ} (hn : n < size) (h : b % (1 <<< size) = (1 <<< size)-1) :
    b.testBit n = true := by
  rw [Nat.shiftLeft_eq, one_mul] at h
  have v := congrArg (fun t => Nat.testBit t n) h
  simpa [hn] using v




end TotientSquares

open TotientSquares OMA.S_oeis_a263992 in
theorem OMA.solution : OMA.R_oeis_a263992_R1.H1 := by
  intro n hn limit
  obtain ⟨hd,h₁,h₂⟩ := certificate
  have sm : n < 10001 := by omega
  constructor
  · intro _
    have hb := extract sm h₁
    rw [Nat.testBit_or,Bool.or_eq_true] at hb
    rcases hb with hit|exception
    · obtain ⟨i,_,hh⟩ := single _ _ _ hit
      obtain ⟨x,hx⟩ := witness hh
      exact (Set.ncard_pos (finite_reps n)).mpr ⟨_,hx⟩
    · simpa [hn.ne'] using position_mem exception
  · intro unique
    have hb := extract sm h₂
    rw [Nat.testBit_or,Bool.or_eq_true] at hb
    rcases hb with hit|exception
    · obtain ⟨i,_,j,_,ne,hi,hj⟩ := double_hit _ _ _ hd hit
      obtain ⟨x,hx⟩ := witness hi
      obtain ⟨y,hy⟩ := witness hj
      have bd := (Set.one_lt_ncard (finite_reps n)).mpr ⟨_,hx,_,hy,
        fun he => ne (by simpa only [recover] using congrArg index he)⟩
      exact ((Nat.ne_of_gt bd) unique).elim
    · simpa [exceptions,hn.ne'] using position_mem exception
