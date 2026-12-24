import OMAReductions.R_mse_3534503_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Kernel-checked range 7501 to 8000 for the stuck prime set step, short lengths

One elimination order of the odd primes up to 8000 works for every bound up to 8000. Each
geometric sum of odd prime length `r` with `2r < 8000` either has a prime factor above 8000,
found by stripping all factors shared with twice the product of the odd primes up to 8000, or
has a prime factor earlier in the order. The kernel checks every pair, in 64 chunks.
-/

namespace OMA.P_mse_3534503_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

/-- Trial division up to `89`, exact below `8100`. -/
def isQ (q : ℕ) : Bool :=
  decide (2 ≤ q) && (List.range 90).all (fun d => decide (d < 2) || decide (q < d * d) || q % d != 0)

lemma isQ_iff {q : ℕ} (hq : q < 8100) : isQ q = true ↔ q.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [isQ, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm hms hdvd => ?_⟩
    have hmm : m * m ≤ q := Nat.le_sqrt.mp hms
    have hmB : m < 90 := by nlinarith
    rcases h m hmB with (h1 | h1) | h1
    · omega
    · omega
    · exact h1 (Nat.mod_eq_zero_of_dvd hdvd)
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun d hd => ?_⟩
    by_contra hc
    simp only [not_or, not_lt, not_not] at hc
    obtain ⟨⟨hd2, hdq⟩, hmod⟩ := hc
    exact h d hd2 (Nat.le_sqrt.mpr hdq) (Nat.dvd_of_mod_eq_zero hmod)

/-- The odd primes up to `8000`, in chunks. -/
def c0 : List ℕ :=
  [3, 317, 733, 1181, 1627, 2137, 2663, 3181, 3677, 4219, 4783, 5333, 5857, 6397, 6983, 7577]

def c1 : List ℕ :=
  [5, 331, 739, 1187, 1637, 2141, 2671, 3187, 3691, 4229, 4787, 5347, 5861, 6421, 6991, 7583]

def c2 : List ℕ :=
  [7, 337, 743, 1193, 1657, 2143, 2677, 3191, 3697, 4231, 4789, 5351, 5867, 6427, 6997, 7589]

def c3 : List ℕ :=
  [11, 347, 751, 1201, 1663, 2153, 2683, 3203, 3701, 4241, 4793, 5381, 5869, 6449, 7001, 7591]

def c4 : List ℕ :=
  [13, 349, 757, 1213, 1667, 2161, 2687, 3209, 3709, 4243, 4799, 5387, 5879, 6451, 7013, 7603]

def c5 : List ℕ :=
  [17, 353, 761, 1217, 1669, 2179, 2689, 3217, 3719, 4253, 4801, 5393, 5881, 6469, 7019, 7607]

def c6 : List ℕ :=
  [19, 359, 769, 1223, 1693, 2203, 2693, 3221, 3727, 4259, 4813, 5399, 5897, 6473, 7027, 7621]

def c7 : List ℕ :=
  [23, 367, 773, 1229, 1697, 2207, 2699, 3229, 3733, 4261, 4817, 5407, 5903, 6481, 7039, 7639]

def c8 : List ℕ :=
  [29, 373, 787, 1231, 1699, 2213, 2707, 3251, 3739, 4271, 4831, 5413, 5923, 6491, 7043, 7643]

def c9 : List ℕ :=
  [31, 379, 797, 1237, 1709, 2221, 2711, 3253, 3761, 4273, 4861, 5417, 5927, 6521, 7057, 7649]

def c10 : List ℕ :=
  [37, 383, 809, 1249, 1721, 2237, 2713, 3257, 3767, 4283, 4871, 5419, 5939, 6529, 7069, 7669]

def c11 : List ℕ :=
  [41, 389, 811, 1259, 1723, 2239, 2719, 3259, 3769, 4289, 4877, 5431, 5953, 6547, 7079, 7673]

def c12 : List ℕ :=
  [43, 397, 821, 1277, 1733, 2243, 2729, 3271, 3779, 4297, 4889, 5437, 5981, 6551, 7103, 7681]

def c13 : List ℕ :=
  [47, 401, 823, 1279, 1741, 2251, 2731, 3299, 3793, 4327, 4903, 5441, 5987, 6553, 7109, 7687]

def c14 : List ℕ :=
  [53, 409, 827, 1283, 1747, 2267, 2741, 3301, 3797, 4337, 4909, 5443, 6007, 6563, 7121, 7691]

def c15 : List ℕ :=
  [59, 419, 829, 1289, 1753, 2269, 2749, 3307, 3803, 4339, 4919, 5449, 6011, 6569, 7127, 7699]

def c16 : List ℕ :=
  [61, 421, 839, 1291, 1759, 2273, 2753, 3313, 3821, 4349, 4931, 5471, 6029, 6571, 7129, 7703]

def c17 : List ℕ :=
  [67, 431, 853, 1297, 1777, 2281, 2767, 3319, 3823, 4357, 4933, 5477, 6037, 6577, 7151, 7717]

def c18 : List ℕ :=
  [71, 433, 857, 1301, 1783, 2287, 2777, 3323, 3833, 4363, 4937, 5479, 6043, 6581, 7159, 7723]

def c19 : List ℕ :=
  [73, 439, 859, 1303, 1787, 2293, 2789, 3329, 3847, 4373, 4943, 5483, 6047, 6599, 7177, 7727]

def c20 : List ℕ :=
  [79, 443, 863, 1307, 1789, 2297, 2791, 3331, 3851, 4391, 4951, 5501, 6053, 6607, 7187, 7741]

def c21 : List ℕ :=
  [83, 449, 877, 1319, 1801, 2309, 2797, 3343, 3853, 4397, 4957, 5503, 6067, 6619, 7193, 7753]

def c22 : List ℕ :=
  [89, 457, 881, 1321, 1811, 2311, 2801, 3347, 3863, 4409, 4967, 5507, 6073, 6637, 7207, 7757]

def c23 : List ℕ :=
  [97, 461, 883, 1327, 1823, 2333, 2803, 3359, 3877, 4421, 4969, 5519, 6079, 6653, 7211, 7759]

def c24 : List ℕ :=
  [101, 463, 887, 1361, 1831, 2339, 2819, 3361, 3881, 4423, 4973, 5521, 6089, 6659, 7213,
    7789]

def c25 : List ℕ :=
  [103, 467, 907, 1367, 1847, 2341, 2833, 3371, 3889, 4441, 4987, 5527, 6091, 6661, 7219,
    7793]

def c26 : List ℕ :=
  [107, 479, 911, 1373, 1861, 2347, 2837, 3373, 3907, 4447, 4993, 5531, 6101, 6673, 7229,
    7817]

def c27 : List ℕ :=
  [109, 487, 919, 1381, 1867, 2351, 2843, 3389, 3911, 4451, 4999, 5557, 6113, 6679, 7237,
    7823]

def c28 : List ℕ :=
  [113, 491, 929, 1399, 1871, 2357, 2851, 3391, 3917, 4457, 5003, 5563, 6121, 6689, 7243,
    7829]

def c29 : List ℕ :=
  [127, 499, 937, 1409, 1873, 2371, 2857, 3407, 3919, 4463, 5009, 5569, 6131, 6691, 7247,
    7841]

def c30 : List ℕ :=
  [131, 503, 941, 1423, 1877, 2377, 2861, 3413, 3923, 4481, 5011, 5573, 6133, 6701, 7253,
    7853]

def c31 : List ℕ :=
  [137, 509, 947, 1427, 1879, 2381, 2879, 3433, 3929, 4483, 5021, 5581, 6143, 6703, 7283,
    7867]

def c32 : List ℕ :=
  [139, 521, 953, 1429, 1889, 2383, 2887, 3449, 3931, 4493, 5023, 5591, 6151, 6709, 7297,
    7873]

def c33 : List ℕ :=
  [149, 523, 967, 1433, 1901, 2389, 2897, 3457, 3943, 4507, 5039, 5623, 6163, 6719, 7307,
    7877]

def c34 : List ℕ :=
  [151, 541, 971, 1439, 1907, 2393, 2903, 3461, 3947, 4513, 5051, 5639, 6173, 6733, 7309,
    7879]

def c35 : List ℕ :=
  [157, 547, 977, 1447, 1913, 2399, 2909, 3463, 3967, 4517, 5059, 5641, 6197, 6737, 7321,
    7883]

def c36 : List ℕ :=
  [163, 557, 983, 1451, 1931, 2411, 2917, 3467, 3989, 4519, 5077, 5647, 6199, 6761, 7331,
    7901]

def c37 : List ℕ :=
  [167, 563, 991, 1453, 1933, 2417, 2927, 3469, 4001, 4523, 5081, 5651, 6203, 6763, 7333,
    7907]

def c38 : List ℕ :=
  [173, 569, 997, 1459, 1949, 2423, 2939, 3491, 4003, 4547, 5087, 5653, 6211, 6779, 7349,
    7919]

def c39 : List ℕ :=
  [179, 571, 1009, 1471, 1951, 2437, 2953, 3499, 4007, 4549, 5099, 5657, 6217, 6781, 7351,
    7927]

def c40 : List ℕ :=
  [181, 577, 1013, 1481, 1973, 2441, 2957, 3511, 4013, 4561, 5101, 5659, 6221, 6791, 7369,
    7933]

def c41 : List ℕ :=
  [191, 587, 1019, 1483, 1979, 2447, 2963, 3517, 4019, 4567, 5107, 5669, 6229, 6793, 7393,
    7937]

def c42 : List ℕ :=
  [193, 593, 1021, 1487, 1987, 2459, 2969, 3527, 4021, 4583, 5113, 5683, 6247, 6803, 7411,
    7949]

def c43 : List ℕ :=
  [197, 599, 1031, 1489, 1993, 2467, 2971, 3529, 4027, 4591, 5119, 5689, 6257, 6823, 7417,
    7951]

def c44 : List ℕ :=
  [199, 601, 1033, 1493, 1997, 2473, 2999, 3533, 4049, 4597, 5147, 5693, 6263, 6827, 7433,
    7963]

def c45 : List ℕ :=
  [211, 607, 1039, 1499, 1999, 2477, 3001, 3539, 4051, 4603, 5153, 5701, 6269, 6829, 7451,
    7993]

def c46 : List ℕ :=
  [223, 613, 1049, 1511, 2003, 2503, 3011, 3541, 4057, 4621, 5167, 5711, 6271, 6833, 7457]

def c47 : List ℕ :=
  [227, 617, 1051, 1523, 2011, 2521, 3019, 3547, 4073, 4637, 5171, 5717, 6277, 6841, 7459]

def c48 : List ℕ :=
  [229, 619, 1061, 1531, 2017, 2531, 3023, 3557, 4079, 4639, 5179, 5737, 6287, 6857, 7477]

def c49 : List ℕ :=
  [233, 631, 1063, 1543, 2027, 2539, 3037, 3559, 4091, 4643, 5189, 5741, 6299, 6863, 7481]

def c50 : List ℕ :=
  [239, 641, 1069, 1549, 2029, 2543, 3041, 3571, 4093, 4649, 5197, 5743, 6301, 6869, 7487]

def c51 : List ℕ :=
  [241, 643, 1087, 1553, 2039, 2549, 3049, 3581, 4099, 4651, 5209, 5749, 6311, 6871, 7489]

def c52 : List ℕ :=
  [251, 647, 1091, 1559, 2053, 2551, 3061, 3583, 4111, 4657, 5227, 5779, 6317, 6883, 7499]

def c53 : List ℕ :=
  [257, 653, 1093, 1567, 2063, 2557, 3067, 3593, 4127, 4663, 5231, 5783, 6323, 6899, 7507]

def c54 : List ℕ :=
  [263, 659, 1097, 1571, 2069, 2579, 3079, 3607, 4129, 4673, 5233, 5791, 6329, 6907, 7517]

def c55 : List ℕ :=
  [269, 661, 1103, 1579, 2081, 2591, 3083, 3613, 4133, 4679, 5237, 5801, 6337, 6911, 7523]

def c56 : List ℕ :=
  [271, 673, 1109, 1583, 2083, 2593, 3089, 3617, 4139, 4691, 5261, 5807, 6343, 6917, 7529]

def c57 : List ℕ :=
  [277, 677, 1117, 1597, 2087, 2609, 3109, 3623, 4153, 4703, 5273, 5813, 6353, 6947, 7537]

def c58 : List ℕ :=
  [281, 683, 1123, 1601, 2089, 2617, 3119, 3631, 4157, 4721, 5279, 5821, 6359, 6949, 7541]

def c59 : List ℕ :=
  [283, 691, 1129, 1607, 2099, 2621, 3121, 3637, 4159, 4723, 5281, 5827, 6361, 6959, 7547]

def c60 : List ℕ :=
  [293, 701, 1151, 1609, 2111, 2633, 3137, 3643, 4177, 4729, 5297, 5839, 6367, 6961, 7549]

def c61 : List ℕ :=
  [307, 709, 1153, 1613, 2113, 2647, 3163, 3659, 4201, 4733, 5303, 5843, 6373, 6967, 7559]

def c62 : List ℕ :=
  [311, 719, 1163, 1619, 2129, 2657, 3167, 3671, 4211, 4751, 5309, 5849, 6379, 6971, 7561]

def c63 : List ℕ :=
  [313, 727, 1171, 1621, 2131, 2659, 3169, 3673, 4217, 4759, 5323, 5851, 6389, 6977, 7573]

def L : List ℕ :=
  c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9 ++ c10 ++ c11 ++ c12 ++ c13 ++ c14 ++ c15 ++ c16 ++ c17 ++ c18 ++ c19 ++ c20 ++ c21 ++ c22 ++ c23 ++ c24 ++ c25 ++ c26 ++ c27 ++ c28 ++ c29 ++ c30 ++ c31 ++ c32 ++ c33 ++ c34 ++ c35 ++ c36 ++ c37 ++ c38 ++ c39 ++ c40 ++ c41 ++ c42 ++ c43 ++ c44 ++ c45 ++ c46 ++ c47 ++ c48 ++ c49 ++ c50 ++ c51 ++ c52 ++ c53 ++ c54 ++ c55 ++ c56 ++ c57 ++ c58 ++ c59 ++ c60 ++ c61 ++ c62 ++ c63

/-- The elimination order. -/
def ord : List ℕ :=
  [131, 157, 167, 173, 199, 223, 241, 271, 293, 317, 383, 389, 401, 409, 419, 421, 443, 457,
    467, 487, 503, 541, 563, 599, 601, 607, 613, 641, 659, 661, 673, 677, 683, 691, 701, 709,
    719, 727, 733, 739, 743, 751, 757, 761, 773, 797, 821, 823, 827, 839, 857, 859, 863, 881,
    883, 887, 907, 911, 929, 937, 977, 983, 997, 1009, 1013, 1019, 1021, 1039, 1051, 1061,
    1063, 1087, 1091, 1093, 1097, 1117, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223,
    1229, 1231, 1237, 1259, 1277, 1283, 1289, 1291, 1297, 1301, 1307, 1319, 1321, 1361, 1373,
    1409, 1423, 1427, 1429, 1433, 1447, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1523, 1531,
    1549, 1559, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663,
    1667, 1669, 1693, 1697, 1709, 1723, 1733, 1741, 1747, 1753, 1777, 1787, 1801, 1811, 1823,
    1831, 1847, 1861, 1871, 1877, 1879, 1889, 1901, 1907, 1931, 1933, 1949, 1951, 1973, 1993,
    1997, 2003, 2011, 2027, 2029, 2053, 2063, 2069, 2083, 2087, 2089, 2099, 2111, 2113, 2129,
    2137, 2141, 2143, 2153, 2161, 2179, 2203, 2213, 2221, 2237, 2239, 2243, 2251, 2269, 2273,
    2281, 2287, 2293, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383,
    2399, 2411, 2417, 2423, 2437, 2441, 2447, 2467, 2477, 2503, 2531, 2539, 2543, 2549, 2551,
    2579, 2593, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2677, 2683, 2687, 2689, 2693, 2707,
    2711, 2719, 2729, 2731, 2741, 2753, 2767, 2777, 2789, 2791, 2797, 2803, 2833, 2837, 2843,
    2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2969, 2971, 2999, 3011,
    3023, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169,
    3181, 3187, 3191, 3209, 3217, 3221, 3251, 3257, 3259, 3271, 3299, 3301, 3307, 3319, 3323,
    3329, 3331, 3343, 3347, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461,
    3463, 3469, 3491, 3499, 3511, 3517, 3529, 3533, 3547, 3557, 3559, 3581, 3583, 3593, 3607,
    3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719,
    3727, 3733, 3739, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853,
    3863, 3881, 3889, 3907, 3911, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003,
    4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4079, 4091, 4093, 4099, 4111, 4127, 4129,
    4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253,
    4259, 4261, 4271, 4273, 4289, 4297, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409,
    4421, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547,
    4549, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4673, 4679, 4691,
    4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4801, 4813, 4817, 4831, 4861,
    4871, 4877, 4889, 4919, 4931, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999,
    5003, 5009, 5011, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5107, 5113, 5119, 5147, 5153,
    5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5279, 5281, 5297, 5303,
    5309, 5323, 5333, 5347, 5351, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441,
    5443, 5449, 5471, 5477, 5479, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569,
    5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5669, 5683, 5689, 5693, 5701,
    5717, 5737, 5741, 5779, 5783, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857,
    5861, 5867, 5869, 5881, 5897, 5903, 5923, 5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037,
    6043, 6047, 6053, 6073, 6079, 6089, 6091, 6101, 6121, 6131, 6143, 6151, 6163, 6173, 6197,
    6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6271, 6299, 6301, 6311, 6323, 6329,
    6337, 6343, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473,
    6481, 6491, 6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619,
    6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6761, 6763,
    6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883,
    6899, 6907, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013,
    7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7159, 7177, 7187,
    7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7331,
    7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489,
    7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589,
    7591, 7603, 7607, 7621, 7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723,
    7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877,
    7883, 7901, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 41, 53, 71, 73, 89, 97, 127,
    137, 151, 179, 197, 227, 229, 233, 251, 257, 269, 281, 283, 307, 311, 331, 337, 349, 353,
    367, 373, 433, 449, 461, 463, 479, 491, 509, 521, 523, 547, 557, 569, 571, 577, 587, 593,
    617, 619, 631, 643, 769, 787, 811, 829, 853, 941, 947, 953, 1031, 1033, 1103, 1123, 1129,
    1151, 1249, 1279, 1303, 1327, 1367, 1381, 1399, 1451, 1453, 1459, 1543, 1553, 1567, 1759,
    1783, 1789, 1867, 1873, 1979, 1987, 1999, 2017, 2081, 2131, 2207, 2267, 2297, 2389, 2393,
    2459, 2473, 2521, 2557, 2591, 2671, 2699, 2713, 2749, 2851, 2857, 2963, 3001, 3019, 3037,
    3203, 3229, 3253, 3313, 3359, 3527, 3539, 3761, 3877, 3917, 4327, 4423, 4663, 4793, 4799,
    4903, 4933, 5021, 5099, 5101, 5273, 5483, 5743, 5749, 5791, 5879, 5927, 6067, 6113, 6133,
    6269, 6277, 6287, 6317, 6353, 6911, 7151, 7193, 7639, 7879, 17, 19, 31, 43, 61, 67, 79,
    83, 101, 107, 109, 149, 163, 181, 191, 193, 211, 239, 263, 277, 313, 347, 379, 397, 431,
    439, 499, 647, 653, 809, 919, 967, 971, 991, 1049, 1069, 1109, 1153, 1439, 1511, 1571,
    1699, 1721, 1913, 2039, 2609, 2801, 2819, 3541, 3571, 4073, 4283, 4561, 4657, 4909, 5381,
    5659, 5711, 6737, 7907, 5, 7, 11, 13, 23, 29, 37, 47, 59, 103, 113, 139, 359, 877, 3467, 3]

/-- Twice the product of `L`. -/
def M : ℕ :=
  1362562009103927516181790697908402630750268671988097668597117777450735527854639563576129618821798992014472833017048220559487787332344887282230720904047852471891741753346204386294918168151772890219951332270658298362660628186041512451772056484590387955087269949474982621146017318119491514546991869648271932400619948094456004043863022635968291120563590445675620901082407103155632986806704622532360840996825822558112672762642769345471035445915290713846270177699946569990328845263378446890842244919134227178993535032097598933440284513533156850116646864071210887303064572399454044798215356122183768500016975527452811120829055353508873584616106772179431159176829871423795935837208781449105929847742228858623446965112744786500825318410061684214243018248670821856737745340051235323187388447395528370641514796690015328002186543346176418786428113554982377747750459154098816479022495074749948815916254425359841265834127833546047456669442589926588844444922830927760126283633937631418702992007132164919929784148317727124333587746382714421216543612197150137622585279680391455004874966637706966516495200756226943452775660642961859201372096194090880178644373327229364547555094819141164426781615856863542701027014969283148506566268029740493028162373587793880672289813797933830108657007642053845972662246051600529779947565703828023315859592096457917732729591995903040051900646050868107512178982246708590347390585704483207863574772553374585425239528990706699173928105285592228478808933344599927710007262458948996293160335797191503164952754774471916413324017078293689947337092097467528677048657651346838808649621500623361359421922543101040323830989265750551803777089044970554805845167358790289673219052375937503614023926370043950397473459412342796452229268349657428721734248423170315775660440693281771023546954339712976513099919898547513407034283025655932384054685870559490732064701561366809174652666891209304000566270609888954422544643269996778334022627705080772051686234408177703504523886131388215284057807612073921935686708448102325517865347532698085025812149137008551409761660546977028182628904984164522480413763163473444936190410788545002445098716963737426343654343863804518392328900035744402556546554738042170307121476048759772014918277984551382580802818096683708110840203514456294196609403904039968085613684728131383809454886244668692580199423153990355161292678391702923641538928845076539952784517286775221562951457542118453128350253051648156518303972918601076931830811719959537023497356410891590928247194878378993677585975261778405687390400573837814167923994619393103283197573985917144752885227420610966097252900845504997761776165937149565279201367059514630079398226833914594640925654594099332130992890674350009433450190926447371744195946316728602762150446481952761126798526465008387398169540737573005951293228032968596650369249451438534373421771951794003458284225722862311693838382865417712259815218216427261492909937096315326034991252139050863745845552317578401492133736760959903844939517570914321584607259184838588598504723420790120682862002354558119184334335654005093812000916556410872099455799342256430716777000794024994267080595230550559599878287525904667925309341545792784991695240039678222714254310070998733670792584665944663600074162960031415482009747966600343028613989131563952532883237176142662010485835316842973245031403070650871264359968240370714635457273644027101396300083268726582240179003628517080189317969878575736790

/-- Strip all factors shared with `M`. -/
def strip : ℕ → ℕ → ℕ
  | 0, n => n
  | k+1, n => if Nat.gcd n M = 1 then n else strip k (n / Nat.gcd n M)

def pairN (p n : ℕ) : Bool :=
  (decide (1 < strip 8 n) && n % strip 8 n == 0 && Nat.gcd (strip 8 n) M == 1) ||
    L.any (fun q => n % q == 0 && decide (ord.idxOf q < ord.idxOf p))

def pairOK (p r : ℕ) : Bool := pairN p ((p ^ r - 1) / (p - 1))

theorem chk0 : (c0.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk1 : (c1.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk2 : (c2.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk3 : (c3.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk4 : (c4.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk5 : (c5.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk6 : (c6.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk7 : (c7.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk8 : (c8.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk9 : (c9.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk10 : (c10.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk11 : (c11.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk12 : (c12.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk13 : (c13.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk14 : (c14.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk15 : (c15.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk16 : (c16.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk17 : (c17.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk18 : (c18.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk19 : (c19.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk20 : (c20.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk21 : (c21.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk22 : (c22.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk23 : (c23.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk24 : (c24.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk25 : (c25.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk26 : (c26.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk27 : (c27.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk28 : (c28.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk29 : (c29.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk30 : (c30.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk31 : (c31.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk32 : (c32.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk33 : (c33.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk34 : (c34.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk35 : (c35.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk36 : (c36.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk37 : (c37.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk38 : (c38.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk39 : (c39.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk40 : (c40.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk41 : (c41.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk42 : (c42.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk43 : (c43.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk44 : (c44.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk45 : (c45.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk46 : (c46.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk47 : (c47.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk48 : (c48.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk49 : (c49.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk50 : (c50.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk51 : (c51.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk52 : (c52.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk53 : (c53.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk54 : (c54.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk55 : (c55.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk56 : (c56.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk57 : (c57.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk58 : (c58.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk59 : (c59.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk60 : (c60.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk61 : (c61.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk62 : (c62.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

theorem chk63 : (c63.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  decide +kernel

lemma all_app {f : ℕ → Bool} {a b : List ℕ} (ha : a.all f = true) (hb : b.all f = true) :
    (a ++ b).all f = true := by
  simp only [List.all_append, ha, hb, Bool.and_self]

theorem check_pairs : (L.all fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true := by
  show (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9 ++ c10 ++ c11 ++ c12 ++ c13 ++ c14 ++ c15 ++ c16 ++ c17 ++ c18 ++ c19 ++ c20 ++ c21 ++ c22 ++ c23 ++ c24 ++ c25 ++ c26 ++ c27 ++ c28 ++ c29 ++ c30 ++ c31 ++ c32 ++ c33 ++ c34 ++ c35 ++ c36 ++ c37 ++ c38 ++ c39 ++ c40 ++ c41 ++ c42 ++ c43 ++ c44 ++ c45 ++ c46 ++ c47 ++ c48 ++ c49 ++ c50 ++ c51 ++ c52 ++ c53 ++ c54 ++ c55 ++ c56 ++ c57 ++ c58 ++ c59 ++ c60 ++ c61 ++ c62 ++ c63).all (fun p => L.all fun r => !decide (2 * r < 8000) || pairOK p r) = true
  exact (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app chk0 chk1) chk2) chk3) chk4) chk5) chk6) chk7) chk8) chk9) chk10) chk11) chk12) chk13) chk14) chk15) chk16) chk17) chk18) chk19) chk20) chk21) chk22) chk23) chk24) chk25) chk26) chk27) chk28) chk29) chk30) chk31) chk32) chk33) chk34) chk35) chk36) chk37) chk38) chk39) chk40) chk41) chk42) chk43) chk44) chk45) chk46) chk47) chk48) chk49) chk50) chk51) chk52) chk53) chk54) chk55) chk56) chk57) chk58) chk59) chk60) chk61) chk62) chk63)

theorem check_L : (L.all fun q => decide (q < 8100) && isQ q && M % q == 0) = true := by
  decide +kernel

theorem check_complete :
    ((List.range 8001).all fun p => !isQ p || decide (p < 3) || L.contains p) = true := by
  decide +kernel

lemma mem_L {p : ℕ} (hp : p.Prime) (h2 : 2 < p) (hX : p ≤ 8000) : p ∈ L := by
  have h := check_complete
  rw [List.all_eq_true] at h
  have := h p (List.mem_range.mpr (by omega))
  have hq : isQ p = true := (isQ_iff (by omega)).mpr hp
  simp only [hq, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq,
    List.contains_iff_mem] at this
  rcases this with h | h
  · omega
  · exact h

lemma L_prop {q : ℕ} (hq : q ∈ L) : q.Prime ∧ q ∣ M := by
  have h := check_L
  rw [List.all_eq_true] at h
  have := h q hq
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
  exact ⟨(isQ_iff this.1.1).mp this.1.2, Nat.dvd_of_mod_eq_zero this.2⟩

lemma pair_wit {p r : ℕ} (hp : p ∈ L) (hr : r ∈ L) (h2r : 2 * r < 8000) :
    ∃ q : ℕ, q.Prime ∧ q ∣ (p ^ r - 1) / (p - 1) ∧ (8000 < q ∨ ord.idxOf q < ord.idxOf p) := by
  have h := check_pairs
  rw [List.all_eq_true] at h
  have h' := h p hp
  rw [List.all_eq_true] at h'
  have h'' := h' r hr
  simp only [h2r, decide_true, Bool.not_true, Bool.false_or] at h''
  simp only [pairOK, pairN, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.any_eq_true] at h''
  rcases h'' with ⟨⟨h1, h2⟩, h3⟩ | ⟨q, hqL, hqd, hqr⟩
  · set m := strip 8 ((p ^ r - 1) / (p - 1)) with hm
    have hqp := Nat.minFac_prime (show m ≠ 1 by omega)
    refine ⟨m.minFac, hqp, (Nat.minFac_dvd m).trans (Nat.dvd_of_mod_eq_zero h2), Or.inl ?_⟩
    by_contra hle
    replace hle := Nat.le_of_not_lt hle
    have hdM : m.minFac ∣ M := by
      rcases Nat.lt_or_ge 2 m.minFac with h | h
      · exact (L_prop (mem_L hqp h hle)).2
      · have h2' : m.minFac = 2 := by have := hqp.two_le; omega
        rw [h2']
        exact Nat.dvd_of_mod_eq_zero (by decide +kernel)
    have := Nat.dvd_gcd (Nat.minFac_dvd m) hdM
    rw [h3] at this
    exact hqp.one_lt.ne' (Nat.dvd_one.mp this)
  · exact ⟨q, (L_prop hqL).1, Nat.dvd_of_mod_eq_zero hqd, Or.inr hqr⟩

theorem finite_range : ∀ P : ℕ, 7500 < P → P ≤ 8000 → ∀ S : Finset ℕ, S.Nonempty →
    (∀ p ∈ S, p.Prime ∧ 2 < p ∧ p ≤ P) →
    ∃ p ∈ S, ∀ r : ℕ, r.Prime → 2 < r → 2 * r < P →
      ∃ q : ℕ, q.Prime ∧ q ∣ (∑ i ∈ Finset.range r, p^i) ∧ (P < q ∨ q ∉ S) := by
  intro P hP14 hPX S hS hSp
  obtain ⟨p, hpS, hmin⟩ := S.exists_min_image (fun x => ord.idxOf x) hS
  obtain ⟨hp, hp2, hpP⟩ := hSp p hpS
  refine ⟨p, hpS, fun r hr hr2 hrP => ?_⟩
  obtain ⟨q, hq, hqd, hqc⟩ := pair_wit (mem_L hp hp2 (by omega)) (mem_L hr hr2 (by omega)) (by omega)
  refine ⟨q, hq, ?_, ?_⟩
  · rw [Nat.geomSum_eq hp.two_le]
    exact hqd
  · rcases hqc with h | h
    · exact Or.inl (by omega)
    · right
      intro hqS
      have := hmin q hqS
      omega

end OMA.P_mse_3534503_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mse_3534503_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  fun P hP hPX => OMA.P_mse_3534503_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1.finite_range P hP hPX
