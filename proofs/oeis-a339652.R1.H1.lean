import OMAReductions.R_oeis_a339652_R1

-- Step oeis-a339652.R1.H1: hypothesis H1 of reduction oeis-a339652.R1
-- Credit: @orangekj
-- Proof: each n with 100 < n ≤ 1000 gets an explicit k ≤ 32800 with r k = n. All r k with
-- k < N = 33280 are digits of one number: for B = 2 ^ 17,
--   (∑ i < N, [i prime] B ^ i) * (∑ j < N, [2 j + 1 prime] B ^ j)
-- has base-B digit r k at position k, with no carries since every digit is at most 2 N + 1 < B.
-- The kernel computes this product once; primality below 258 ^ 2 is coprimality with 257!.

namespace OMA.P_oeis_a339652_R1_H1

open OMA.S_oeis_a339652 Finset Polynomial

abbrev B : ℕ := 2 ^ 17

abbrev N : ℕ := 65 * 2 ^ 9

def tp (p : ℕ) : Bool :=
  if p ≤ 257 then decide p.Prime else Nat.gcd p (Nat.factorial 257) == 1

theorem tp_iff {p : ℕ} (hp : p < 66564) : tp p = true ↔ p.Prime := by
  unfold tp
  split
  · exact decide_eq_true_iff
  rename_i hle
  rw [beq_iff_eq, ← Nat.Coprime, Nat.coprime_factorial_iff (by omega)]
  constructor
  · intro hm
    by_contra hn
    have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hn
    have := Nat.pow_le_pow_left (show 258 ≤ p.minFac by omega) 2
    omega
  · intro h
    rw [h.minFac_eq]
    omega

def run (f : ℕ → Bool) (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | c + 1 => run f s c + (if f (s + c) then B ^ c else 0)

def tree (f : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, s => run f s 65 * B ^ s
  | d + 1, s => tree f d s + tree f d (s + 65 * 2 ^ d)

def g (f : ℕ → Bool) (i : ℕ) : ℕ := if f i then B ^ i else 0

theorem run_eq (f : ℕ → Bool) (s c : ℕ) :
    run f s c * B ^ s = ∑ i ∈ range c, g f (s + i) := by
  induction c with
  | zero => simp [run]
  | succ c ih =>
    rw [run, add_mul, ih, sum_range_succ]
    congr 1
    by_cases h : f (s + c) <;> simp [h, g, pow_add, mul_comm]

theorem tree_eq (f : ℕ → Bool) (d s : ℕ) :
    tree f d s = ∑ i ∈ range (65 * 2 ^ d), g f (s + i) := by
  induction d generalizing s with
  | zero => simp [tree, run_eq]
  | succ d ih =>
    rw [tree, ih, ih, show 65 * 2 ^ (d + 1) = 65 * 2 ^ d + 65 * 2 ^ d by ring, sum_range_add]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [add_assoc]

def fo (j : ℕ) : Bool := tp (2 * j + 1)

def V : ℕ := tree tp 9 0 * tree fo 9 0

theorem low_lt (b : ℕ) (c : ℕ → ℕ) (k : ℕ) (hc : ∀ m < k, c m < b) :
    ∑ m ∈ range k, c m * b ^ m < b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, pow_succ]
    have h0 := ih (fun m hm => hc m (by omega))
    have h1 : (c k + 1) * b ^ k ≤ b * b ^ k := Nat.mul_le_mul_right _ (hc k (by omega))
    nlinarith

theorem digit (b : ℕ) (c : ℕ → ℕ) (M k : ℕ) (hk : k < M) (hc : ∀ m < M, c m < b) :
    (∑ m ∈ range M, c m * b ^ m) / b ^ k % b = c k := by
  have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le _) (hc k hk)
  obtain ⟨t, rfl⟩ : ∃ t, M = k + 1 + t := ⟨M - (k + 1), by omega⟩
  rw [sum_range_add, sum_range_succ]
  have hlo := low_lt b c k (fun m hm => hc m (by omega))
  set R := ∑ x ∈ range t, c (k + 1 + x) * b ^ x with hR
  have hrest : ∑ x ∈ range t, c (k + 1 + x) * b ^ (k + 1 + x) = b ^ k * (b * R) := by
    rw [hR, mul_sum, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [pow_add, pow_add, pow_one]
    ring
  rw [hrest, show (∑ m ∈ range k, c m * b ^ m) + c k * b ^ k + b ^ k * (b * R)
      = (∑ m ∈ range k, c m * b ^ m) + b ^ k * (c k + b * R) by ring,
    Nat.add_mul_div_left _ _ (pow_pos hb k), Nat.div_eq_of_lt hlo, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc k (by omega))]

theorem eval_sum (b : ℕ) (u : ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ range n, C (u i) * X ^ i : ℕ[X]).eval b = ∑ i ∈ range n, u i * b ^ i := by
  simp [eval_finsetSum]

theorem coeff_sum (u : ℕ → ℕ) (n m : ℕ) :
    (∑ i ∈ range n, C (u i) * X ^ i : ℕ[X]).coeff m = if m < n then u m else 0 := by
  rw [finsetSum_coeff]
  simp

theorem deg_sum (u : ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ range n, C (u i) * X ^ i : ℕ[X]).natDegree ≤ n := by
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (by simp at hi; omega)

theorem coeff_le (u v : ℕ → ℕ) (hu : ∀ i, u i ≤ 1) (hv : ∀ j, v j ≤ 1) (n m : ℕ) :
    ((∑ i ∈ range n, C (u i) * X ^ i : ℕ[X]) * ∑ j ∈ range n, C (v j) * X ^ j).coeff m
      ≤ m + 1 := by
  rw [coeff_mul]
  calc _ ≤ ∑ x ∈ antidiagonal m, 1 := sum_le_sum fun x _ => ?_
    _ = m + 1 := by simp
  rw [coeff_sum, coeff_sum]
  have h1 : (if x.1 < n then u x.1 else 0) ≤ 1 := by split_ifs <;> simp [hu]
  have h2 : (if x.2 < n then v x.2 else 0) ≤ 1 := by split_ifs <;> simp [hv]
  calc _ ≤ 1 * 1 := Nat.mul_le_mul h1 h2
    _ = 1 := rfl

def a1 (i : ℕ) : ℕ := if i.Prime then 1 else 0

def b1 (j : ℕ) : ℕ := if (2 * j + 1).Prime then 1 else 0

theorem g_tp (i : ℕ) (hi : i < 66564) : g tp i = a1 i * B ^ i := by
  unfold g a1
  by_cases h : i.Prime
  · rw [if_pos ((tp_iff hi).mpr h), if_pos h, one_mul]
  · have e : tp i = false := Bool.eq_false_iff.mpr fun e => h ((tp_iff hi).mp e)
    rw [e, if_neg h, zero_mul]
    rfl

theorem g_fo (j : ℕ) (hj : 2 * j + 1 < 66564) : g fo j = b1 j * B ^ j := by
  unfold g b1 fo
  by_cases h : (2 * j + 1).Prime
  · rw [if_pos ((tp_iff hj).mpr h), if_pos h, one_mul]
  · have e : tp (2 * j + 1) = false := Bool.eq_false_iff.mpr fun e => h ((tp_iff hj).mp e)
    rw [e, if_neg h, zero_mul]
    rfl

theorem N_eq : (65 * 2 ^ 9 : ℕ) = N := rfl

theorem V_eq : V = (∑ i ∈ range N, a1 i * B ^ i) * ∑ j ∈ range N, b1 j * B ^ j := by
  have hN : N = 33280 := rfl
  unfold V
  rw [tree_eq, tree_eq, N_eq]
  refine congrArg₂ (· * ·) (sum_congr rfl fun i hi => ?_) (sum_congr rfl fun j hj => ?_)
  · rw [mem_range] at hi
    rw [zero_add, g_tp i (by omega)]
  · rw [mem_range] at hj
    rw [zero_add, g_fo j (by omega)]

theorem coeff_eq (n k : ℕ) (hk : k < n) :
    ((∑ i ∈ range n, C (a1 i) * X ^ i : ℕ[X]) * ∑ j ∈ range n, C (b1 j) * X ^ j).coeff k
      = r k := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, r, card_filter]
  refine sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := by simp at hi; omega
  simp only [coeff_sum]
  rw [if_pos (by omega), if_pos (by omega), show 2 * k + 1 - 2 * i = 2 * (k - i) + 1 by omega]
  unfold a1 b1
  split_ifs <;> simp_all

theorem key_gen (b n k : ℕ) (hk : k < n) (hb : 2 * n + 1 < b) :
    ((∑ i ∈ range n, a1 i * b ^ i) * ∑ j ∈ range n, b1 j * b ^ j) / b ^ k % b = r k := by
  rw [← eval_sum, ← eval_sum, ← eval_mul,
    eval_eq_sum_range' (n := 2 * n + 1)
      (lt_of_le_of_lt (natDegree_mul_le.trans (add_le_add (deg_sum _ _) (deg_sum _ _)))
        (by omega)),
    digit b _ (2 * n + 1) k (by omega), coeff_eq n k hk]
  intro m hm
  have := coeff_le a1 b1 (fun i => by unfold a1; split_ifs <;> simp)
    (fun j => by unfold b1; split_ifs <;> simp) n m
  omega

theorem key (k : ℕ) (hk : k < N) : V / B ^ k % B = r k := by
  rw [V_eq]
  exact key_gen B N k hk (by decide)

def W : List ℕ := [
    892, 1192, 1297, 997, 1270, 1252, 1342, 1564, 1447, 1267, 1387, 1666, 1477, 1102,
    1072, 2224, 1432, 1864, 2146, 1372, 1492, 1537, 1597, 1552, 1501, 1462, 1672, 1207,
    2086, 1417, 1402, 1612, 1312, 1822, 2110, 1567, 1927, 1867, 1882, 1762, 1792, 2236,
    2458, 1972, 2032, 1522, 2716, 2122, 2197, 1957, 2002, 2914, 2935, 1897, 1627, 2530,
    2317, 2194, 1837, 1852, 2635, 2182, 2167, 2272, 2407, 2062, 2320, 2740, 1732, 2647,
    2542, 3013, 2950, 2482, 2662, 2512, 2242, 2227, 2437, 1942, 3055, 2977, 2752, 2797,
    3034, 2257, 2656, 2047, 2707, 2422, 2812, 3037, 2842, 2152, 3127, 2362, 2962, 2632,
    2827, 3919, 2467, 3538, 2902, 3247, 3142, 4510, 3118, 3187, 2572, 3367, 4108, 4339,
    3322, 3427, 3352, 3397, 3262, 3472, 3895, 3487, 3577, 3277, 2932, 3022, 2677, 3592,
    3811, 2782, 4801, 3580, 4063, 3742, 3652, 3532, 3052, 3097, 5044, 4546, 3922, 4075,
    3787, 3307, 4237, 3217, 5230, 3382, 2992, 2887, 3802, 3202, 3547, 4507, 3712, 4222,
    4267, 4162, 4102, 5278, 3517, 4945, 3877, 3997, 4273, 4552, 5281, 4477, 5560, 4819,
    3952, 4132, 4342, 4642, 4522, 3727, 4192, 4732, 4837, 4957, 4612, 4597, 3622, 3412,
    6376, 3937, 4417, 3832, 4927, 4657, 4792, 4387, 6808, 5137, 5050, 4537, 4207, 4582,
    5122, 4867, 6016, 4147, 5392, 5587, 4252, 6058, 5332, 5707, 5572, 5002, 5677, 7840,
    4357, 5785, 4702, 6331, 6220, 5602, 5227, 5437, 5977, 6751, 5347, 5428, 5782, 5596,
    4042, 5869, 4672, 5167, 7171, 6547, 4567, 4462, 4972, 7705, 5902, 6172, 5737, 6232,
    5482, 4882, 5872, 6292, 6277, 5842, 6427, 5557, 6442, 6397, 8440, 6817, 6307, 6322,
    6577, 6127, 5302, 5407, 4987, 5947, 4777, 6187, 5617, 8530, 7864, 6622, 9349, 5857,
    6652, 5362, 6814, 5512, 5827, 6862, 6952, 6022, 8284, 8368, 5692, 7675, 7042, 6997,
    7282, 6697, 7318, 7657, 8074, 5722, 6532, 6742, 9553, 6682, 5197, 9421, 7687, 7732,
    8851, 7747, 6037, 9019, 7597, 5932, 10591, 7642, 6847, 8197, 8794, 7852, 8017, 7417,
    7957, 9091, 6727, 7987, 6562, 7738, 9271, 7912, 7312, 7882, 8527, 8467, 7777, 8317,
    7762, 6457, 7342, 9613, 7522, 6247, 8617, 9985, 9859, 8047, 8512, 8746, 10300, 7897,
    7552, 9037, 9145, 8632, 7012, 6877, 6142, 11719, 7087, 9007, 6772, 8722, 6352, 9367,
    7297, 8752, 10216, 8092, 7192, 8812, 9277, 8002, 9460, 8932, 9202, 10489, 9901, 9232,
    9382, 9427, 8602, 7402, 13291, 6982, 10909, 9412, 9622, 8677, 7672, 9418, 8797, 7717,
    8287, 8332, 12109, 11455, 9142, 10930, 8482, 8827, 9772, 10192, 9052, 7612, 7927, 10057,
    9067, 9802, 9547, 10252, 9532, 9457, 9352, 10597, 8992, 9997, 9157, 9307, 10357, 8137,
    12001, 8242, 9322, 10387, 13201, 10783, 10267, 8557, 8347, 14173, 9832, 10777, 10612, 10957,
    10072, 11227, 10117, 9847, 10462, 9262, 10912, 10522, 10732, 12736, 8767, 9487, 11665, 8032,
    11002, 15544, 8452, 10042, 9397, 11482, 11272, 10402, 11617, 11512, 11887, 10582, 10627, 9082,
    13009, 11959, 11752, 10687, 11842, 8977, 7507, 10312, 13450, 11782, 9607, 11722, 11137, 13576,
    11875, 11872, 11017, 9292, 10147, 12277, 9502, 11947, 15076, 10642, 9652, 10027, 12316, 11896,
    8872, 11542, 8662, 18103, 12487, 9712, 11407, 11467, 12667, 11827, 14734, 11902, 12694, 12820,
    10447, 12922, 12802, 13027, 11302, 14374, 11092, 15790, 17896, 11857, 12892, 13297, 12607, 12322,
    13237, 13207, 12247, 14866, 15445, 17059, 12367, 16846, 13792, 11212, 10342, 14731, 14458, 10552,
    13312, 13507, 11992, 12937, 15865, 12832, 11077, 12682, 13837, 10657, 12397, 13732, 14212, 13042,
    12382, 14605, 13927, 12112, 15739, 14032, 10237, 12292, 12457, 13132, 11962, 14047, 14497, 14557,
    13537, 20158, 13357, 11707, 14362, 14482, 13162, 11287, 11797, 15022, 13627, 10867, 14632, 14902,
    16138, 14512, 11497, 13642, 16831, 14812, 13972, 11392, 15517, 13513, 12337, 15142, 12022, 15202,
    15052, 13897, 12232, 19849, 9817, 13117, 13747, 15292, 12787, 13552, 14392, 14152, 15823, 14452,
    12547, 12622, 18406, 19783, 13777, 15712, 14527, 12442, 14572, 15652, 17803, 15007, 18301, 12652,
    15457, 14272, 15352, 15997, 20344, 12862, 14137, 16357, 17146, 12757, 16600, 16522, 14722, 16072,
    15442, 16162, 15577, 16267, 13492, 16243, 15361, 18616, 14932, 16777, 16285, 14662, 15097, 13072,
    17107, 13177, 16837, 16552, 17152, 17032, 16372, 15307, 14107, 15937, 10972, 15682, 17347, 16822,
    16102, 12127, 16927, 15502, 14017, 17392, 17887, 13807, 15112, 15892, 13597, 17356, 18385, 13702,
    14602, 11602, 13942, 19561, 16972, 16042, 14917, 18907, 15262, 17092, 17752, 17512, 17542, 17962,
    14227, 14542, 18247, 16732, 17767, 13912, 16447, 13387, 14752, 16282, 16417, 19042, 18700, 16477,
    20506, 14857, 18502, 18052, 24598, 18652, 18982, 18472, 15277, 15922, 21304, 16702, 16516, 15067,
    18787, 21388, 18826, 21631, 18862, 14647, 19432, 16387, 15382, 18367, 18877, 19102, 22375, 12967,
    17977, 19447, 17257, 17527, 16582, 19027, 22270, 18364, 19312, 18595, 19537, 19462, 18457, 23509,
    16087, 15487, 25915, 17452, 16012, 20611, 18592, 17647, 16117, 21619, 13282, 18037, 17407, 16672,
    17842, 20512, 19252, 14437, 20722, 14332, 19672, 18997, 24223, 19912, 14962, 15802, 18817, 16327,
    20932, 18067, 18487, 19147, 19750, 16537, 20905, 18382, 16222, 18727, 16642, 21142, 19492, 18397,
    19207, 15172, 19702, 21637, 17377, 21382, 21082, 29341, 25030, 25993, 20797, 21172, 21397, 18562,
    16852, 19519, 19222, 17242, 21955, 21817, 22537, 20812, 22249, 23383, 25426, 20884, 18892, 19597,
    17272, 20092, 21712, 21976, 21772, 23698, 22507, 21652, 21502, 21727, 18007, 21562, 22237, 18217,
    19552, 22012, 19387, 17797, 21097, 20047, 15592, 22612, 23167, 23407, 26188, 22672, 17692, 22492,
    22387, 17482, 17587, 19987, 22447, 21622, 22867, 20572, 22957, 20707, 21607, 26575, 21967, 18322,
    27205, 23557, 21292, 21517, 27415, 25966, 23737, 15697, 26365, 20542, 18637, 23917, 19267, 25840,
    25714, 23032, 31141, 25336, 23740, 17062, 24160, 22552, 21937, 23752, 21742, 26260, 22402, 24382,
    20182, 32800, 23062, 20962, 24217, 18112, 22567, 21202, 19372, 19477, 21697, 23341, 19162, 19897,
    26134, 25072, 23947, 19582, 16747, 16957, 24247, 19687, 22132, 24112, 22327, 22717, 21802, 25192,
    23482, 18742, 25927, 28099
  ]

def ok (v : ℕ) : Bool :=
  (List.range 900).all fun i =>
    decide (0 < W.getD i 0) && decide (W.getD i 0 < N) &&
      (v >>> (17 * W.getD i 0) % B == 101 + i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem ok_V : ok V = true := by decide +kernel

end OMA.P_oeis_a339652_R1_H1

open OMA.S_oeis_a339652 in
theorem OMA.solution : OMA.R_oeis_a339652_R1.H1 := by
  intro n h1 h2
  have h := OMA.P_oeis_a339652_R1_H1.ok_V
  unfold OMA.P_oeis_a339652_R1_H1.ok at h
  rw [List.all_eq_true] at h
  have hi := h (n - 101) (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hi
  obtain ⟨⟨hk0, hkN⟩, hval⟩ := hi
  rw [Nat.shiftRight_eq_div_pow, pow_mul, OMA.P_oeis_a339652_R1_H1.key _ hkN,
    show 101 + (n - 101) = n by omega] at hval
  classical
  have hex : ∃ k, 0 < k ∧ r k = n := ⟨_, hk0, hval⟩
  unfold a
  rw [dif_pos hex]
  exact (Nat.find_spec hex).1
