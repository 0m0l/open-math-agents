import OMAReductions.R_oeis_a271365_R1

/-!
# Positive and multiple five-power representations up to 10000
Credit: @Oceanswave

A label encodes the four nonsquare bases in mixed radix. Its bit set is the
translate of the positive squares by the sum of those four powers. We certify
coverage by one label everywhere, and by two different labels off the exception
list. Only the selected labels matter; each produces actual representations.
-/
namespace FivePowers
abbrev Tuple := ℕ × ℕ × ℕ × ℕ × ℕ
def reps (n : ℕ) : Set Tuple := {t | 0 < t.1 ∧
  t.1^2+t.2.1^3+t.2.2.1^4+t.2.2.2.1^5+t.2.2.2.2^6=n}

lemma finite_reps (n : ℕ) : (reps n).Finite := by
  apply (Set.finite_Iic ((n,n,n,n,n) : Tuple)).subset
  rintro ⟨u,v,x,y,z⟩ ⟨_,he⟩
  change u ≤ n ∧ v ≤ n ∧ x ≤ n ∧ y ≤ n ∧ z ≤ n
  have bound (a e : ℕ) (h : e ≠ 0) := Nat.le_self_pow h a
  dsimp at he
  exact ⟨(bound u 2 (by decide)).trans (by omega),
    (bound v 3 (by decide)).trans (by omega),(bound x 4 (by decide)).trans (by omega),
    (bound y 5 (by decide)).trans (by omega),(bound z 6 (by decide)).trans (by omega)⟩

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

def decode (i : ℕ) := (i%22,i/22%11,i/22/11%7,i/22/11/7)
def encode (q : ℕ × ℕ × ℕ × ℕ) := q.1 + 22*(q.2.1+11*(q.2.2.1+7*q.2.2.2))
lemma recover (i : ℕ) : encode (decode i) = i := by simp [encode,decode,Nat.mod_add_div]
def offset (q : ℕ × ℕ × ℕ × ℕ) := q.1^3 + q.2.1^4 + q.2.2.1^5 + q.2.2.2^6
def squares := positions ((List.range 100).map fun j => (j+1)^2)
def label (i : ℕ) := squares <<< offset (decode i)

lemma translate {i n : ℕ} (h : (label i).testBit n = true) : ∃ u, (u,decode i) ∈ reps n := by
  simp only [label,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨j,_,hj⟩ := List.mem_map.mp (position_mem h.2)
  refine ⟨j+1,Nat.zero_lt_succ _,?_⟩
  change (j+1)^2+_+_+_+_=n
  dsimp only [Prod.fst,Prod.snd]
  dsimp [offset] at h hj
  omega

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


/-- A covering subfamily of the mixed-radix labels. -/
def labels : List ℕ := [
  0, 1694, 3388, 1936, 3630, 1958, 3652, 528, 3916, 2244, 2245, 1741, 3699, 2227, 2420,
  2442, 1760, 2443, 1960, 1787, 2029, 550, 1959, 4182, 2423, 3721, 729, 3435, 557, 5566,
  1938, 1806, 5085, 3743, 2447, 2511, 94, 44, 3500, 5087, 734, 4184, 5676, 2004, 5172,
  2203, 3967, 2202, 5832, 2249, 3503, 134, 5860, 3654, 1762, 971, 4011, 5874, 5698, 844,
  3940, 4006, 3985, 4125, 1939, 1107, 90, 2200, 2729, 5457, 5876, 1961, 6143, 3483, 3895,
  2, 6053, 3436, 4434, 4490, 1743, 781, 2510, 5199, 5420, 2013, 487, 836, 4406, 2580,
  2201, 3, 2225, 3789, 5600, 1696, 1283, 5221, 5336, 5417, 5151, 4495, 4212, 6050, 2180,
  2002, 2337, 2448, 643, 5440, 3906, 1699, 5705, 2574, 2971, 2761, 3796, 3975, 4620, 597,
  5681, 1811, 2739, 3653, 6407, 47, 6297, 1047, 4181, 4645, 2706, 2223, 3923, 1034, 115,
  7348, 6052, 3655, 1111, 5381, 3432, 1322, 3656, 5861, 1697, 7088, 5240, 1276, 2246, 5657,
  1018, 7572, 2579, 4276, 4139, 5882, 132, 6844, 4117, 1127, 794, 7616, 7575, 530, 3000,
  616, 7306, 6077, 4457, 7810, 5611, 3434, 850, 6161, 2291, 599, 2475, 2437, 2041, 6210,
  486, 6848, 1969, 983, 5699, 3676, 497, 7110, 2205, 5649, 4268, 2224, 2183, 6217, 2685,
  5658, 7312, 2530, 6139, 46, 1327, 542, 4678, 3662, 7556, 2012, 2035, 2526, 7026, 888,
  4632, 5460, 1809, 3392, 7836, 6230, 2381, 1286, 7755, 6404, 3875, 5878, 2426, 5353, 2548,
  7021, 491, 1977, 2178, 2222, 4511, 3390, 4272, 3674, 7304, 3745, 6917, 1814, 3949, 7823,
  7535, 5423, 2181, 7596, 2074, 2933, 4522, 981, 3649, 2068, 7863, 3564, 5633, 7173, 3874,
  2950, 5161, 1135, 2753, 5902, 1899, 2919, 2949, 5614, 776, 5729, 5971, 4752, 3918, 2488,
  3677, 1306, 782, 3476, 4467, 3896, 5837, 3814, 3707, 7425, 2742, 4444, 5282, 5526, 7882,
  3044, 7643, 6085, 4195, 552, 6079, 6129, 2288, 7172, 2861, 3524, 4675, 4400, 5962, 2093,
  2734, 1041, 3024, 6226, 1981, 3719, 4753, 5899, 5175, 4933, 2763, 5588, 1982, 3479, 2536,
  541, 828, 3957, 4158, 3454, 7811, 1501, 5816, 5162, 1029, 3169, 3037, 5769, 6830, 7582,
  4131, 8031, 5812, 3723, 7577, 3577, 7319, 6187, 3547, 1502, 7883, 4210, 2384, 2868, 1713,
  2750, 3697, 7635, 7131, 5943, 6055, 6408, 2911, 6851, 6918, 4368, 484, 3894, 1100, 1740,
  4183, 2293, 4693, 7668, 4197, 3522, 157, 6252, 3702, 1328, 6895, 7271, 2290, 1894, 3830,
  6190, 5959, 8052, 6096, 6845, 5, 1259, 2230, 6213, 1133, 101, 587, 5869, 1271, 5914,
  548, 2928, 1103, 4162, 2689, 6298, 7376, 1965, 2211, 2306, 5082, 3983, 4116, 5855, 6119,
  5834, 5593, 3548, 2430, 6236, 3927, 6305, 5145, 4356, 2486, 4774, 2927, 2444, 2777, 847,
  6216, 3951, 2266, 2046, 5369, 5084, 1344, 4403, 641, 6782, 6892, 2057, 4743, 2061, 7546,
  4048, 6359, 6360, 5745, 7991, 6561, 3681, 535, 6124, 7819, 5159, 7585, 3872, 4202, 2796,
  3633, 5944, 489, 3657, 2491, 6121, 4471, 4120, 4142, 3593, 8105, 5334, 2303, 594, 6557,
  3829, 2532, 3016, 5480, 5195, 7857, 7840, 1858, 1837, 6534, 1738, 792, 6864, 1804, 7370,
  7150, 2752, 4248, 3280, 7043, 7791, 1037, 5173, 4513, 4755, 4118, 3700, 1941, 3679, 1039,
  203, 5176, 6629, 7602, 3050, 3407, 1716, 770, 6116, 4664, 3058, 3939, 6140, 5833, 6340,
  2711, 1765, 6122, 4494, 8083, 4895, 7821, 242, 286, 1980, 1012, 3498, 5214, 1937, 5347,
  5831, 1739, 1761, 4203, 5435, 2575, 1718, 4028, 4205, 3787]

def exceptions : List ℕ := [0,1,8,15,16,23,24,56]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
lemma certificate : labels.Nodup ∧
    ((hits label labels).1 ||| 1) % (1 <<< 10001) = (1 <<< 10001)-1 ∧
    ((hits label labels).2 ||| positions exceptions) % (1 <<< 10001) = (1 <<< 10001)-1 := by
  decide +kernel

lemma extract {b n size : ℕ} (hn : n < size) (h : b % (1 <<< size) = (1 <<< size)-1) :
    b.testBit n = true := by
  rw [Nat.shiftLeft_eq, one_mul] at h
  have v := congrArg (fun t => Nat.testBit t n) h
  simpa [hn] using v

end FivePowers

open FivePowers in
theorem OMA.solution : OMA.R_oeis_a271365_R1.H1 := by
  intro n hn hu
  have nz : n ≠ 0 := by omega
  have small : n < 10001 := by omega
  obtain ⟨hd,c₁,c₂⟩ := certificate
  have h₁ := extract small c₁
  simp [Nat.testBit_one_eq_true_iff_self_eq_zero,nz] at h₁
  obtain ⟨i,_,hi⟩ := single _ _ n h₁
  obtain ⟨u,hu'⟩ := translate hi
  refine ⟨(Set.ncard_pos (finite_reps n)).mpr ⟨_,hu'⟩,?_⟩
  intro unique
  have h₂ := extract small c₂
  rw [Nat.testBit_or,Bool.or_eq_true] at h₂
  rcases h₂ with many | exceptional
  · obtain ⟨i,_,j,_,ne,hi,hj⟩ := double_hit _ _ n hd many
    obtain ⟨u,hu'⟩ := translate hi
    obtain ⟨v,hv'⟩ := translate hj
    have distinct : (u,decode i) ≠ (v,decode j) := by
      intro e
      exact ne (by simpa only [recover] using congrArg (fun t : Tuple => encode t.2) e)
    have bound := (Set.one_lt_ncard (finite_reps n)).mpr ⟨_,hu',_,hv',distinct⟩
    exact False.elim ((Nat.ne_of_gt bound) unique)
  · simpa [exceptions,nz] using position_mem exceptional
