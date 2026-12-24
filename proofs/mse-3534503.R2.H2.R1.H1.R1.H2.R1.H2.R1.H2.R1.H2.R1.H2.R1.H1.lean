import OMAReductions.R_mse_3534503_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Kernel-checked range 6001 to 6500 for the stuck prime set step

One elimination order of the odd primes up to 6500 works for every bound up to 6500. Each
geometric sum of odd prime length either has a prime factor above 6500, found by stripping
all factors shared with twice the product of the odd primes up to 6500, or has a prime factor
earlier in the order. The kernel checks every pair, in 56 chunks.
-/

namespace OMA.P_mse_3534503_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2

/-- Trial division up to `81`, exact below `6724`. -/
def isQ (q : ℕ) : Bool :=
  decide (2 ≤ q) && (List.range 82).all (fun d => decide (d < 2) || decide (q < d * d) || q % d != 0)

lemma isQ_iff {q : ℕ} (hq : q < 6724) : isQ q = true ↔ q.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [isQ, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm hms hdvd => ?_⟩
    have hmm : m * m ≤ q := Nat.le_sqrt.mp hms
    have hmB : m < 82 := by nlinarith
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

/-- The odd primes up to `6500`, in chunks. -/
def c0 : List ℕ :=
  [3, 271, 619, 1013, 1429, 1831, 2273, 2707, 3181, 3617, 4079, 4561, 5023, 5521, 6029, 6491]

def c1 : List ℕ :=
  [5, 277, 631, 1019, 1433, 1847, 2281, 2711, 3187, 3623, 4091, 4567, 5039, 5527, 6037]

def c2 : List ℕ :=
  [7, 281, 641, 1021, 1439, 1861, 2287, 2713, 3191, 3631, 4093, 4583, 5051, 5531, 6043]

def c3 : List ℕ :=
  [11, 283, 643, 1031, 1447, 1867, 2293, 2719, 3203, 3637, 4099, 4591, 5059, 5557, 6047]

def c4 : List ℕ :=
  [13, 293, 647, 1033, 1451, 1871, 2297, 2729, 3209, 3643, 4111, 4597, 5077, 5563, 6053]

def c5 : List ℕ :=
  [17, 307, 653, 1039, 1453, 1873, 2309, 2731, 3217, 3659, 4127, 4603, 5081, 5569, 6067]

def c6 : List ℕ :=
  [19, 311, 659, 1049, 1459, 1877, 2311, 2741, 3221, 3671, 4129, 4621, 5087, 5573, 6073]

def c7 : List ℕ :=
  [23, 313, 661, 1051, 1471, 1879, 2333, 2749, 3229, 3673, 4133, 4637, 5099, 5581, 6079]

def c8 : List ℕ :=
  [29, 317, 673, 1061, 1481, 1889, 2339, 2753, 3251, 3677, 4139, 4639, 5101, 5591, 6089]

def c9 : List ℕ :=
  [31, 331, 677, 1063, 1483, 1901, 2341, 2767, 3253, 3691, 4153, 4643, 5107, 5623, 6091]

def c10 : List ℕ :=
  [37, 337, 683, 1069, 1487, 1907, 2347, 2777, 3257, 3697, 4157, 4649, 5113, 5639, 6101]

def c11 : List ℕ :=
  [41, 347, 691, 1087, 1489, 1913, 2351, 2789, 3259, 3701, 4159, 4651, 5119, 5641, 6113]

def c12 : List ℕ :=
  [43, 349, 701, 1091, 1493, 1931, 2357, 2791, 3271, 3709, 4177, 4657, 5147, 5647, 6121]

def c13 : List ℕ :=
  [47, 353, 709, 1093, 1499, 1933, 2371, 2797, 3299, 3719, 4201, 4663, 5153, 5651, 6131]

def c14 : List ℕ :=
  [53, 359, 719, 1097, 1511, 1949, 2377, 2801, 3301, 3727, 4211, 4673, 5167, 5653, 6133]

def c15 : List ℕ :=
  [59, 367, 727, 1103, 1523, 1951, 2381, 2803, 3307, 3733, 4217, 4679, 5171, 5657, 6143]

def c16 : List ℕ :=
  [61, 373, 733, 1109, 1531, 1973, 2383, 2819, 3313, 3739, 4219, 4691, 5179, 5659, 6151]

def c17 : List ℕ :=
  [67, 379, 739, 1117, 1543, 1979, 2389, 2833, 3319, 3761, 4229, 4703, 5189, 5669, 6163]

def c18 : List ℕ :=
  [71, 383, 743, 1123, 1549, 1987, 2393, 2837, 3323, 3767, 4231, 4721, 5197, 5683, 6173]

def c19 : List ℕ :=
  [73, 389, 751, 1129, 1553, 1993, 2399, 2843, 3329, 3769, 4241, 4723, 5209, 5689, 6197]

def c20 : List ℕ :=
  [79, 397, 757, 1151, 1559, 1997, 2411, 2851, 3331, 3779, 4243, 4729, 5227, 5693, 6199]

def c21 : List ℕ :=
  [83, 401, 761, 1153, 1567, 1999, 2417, 2857, 3343, 3793, 4253, 4733, 5231, 5701, 6203]

def c22 : List ℕ :=
  [89, 409, 769, 1163, 1571, 2003, 2423, 2861, 3347, 3797, 4259, 4751, 5233, 5711, 6211]

def c23 : List ℕ :=
  [97, 419, 773, 1171, 1579, 2011, 2437, 2879, 3359, 3803, 4261, 4759, 5237, 5717, 6217]

def c24 : List ℕ :=
  [101, 421, 787, 1181, 1583, 2017, 2441, 2887, 3361, 3821, 4271, 4783, 5261, 5737, 6221]

def c25 : List ℕ :=
  [103, 431, 797, 1187, 1597, 2027, 2447, 2897, 3371, 3823, 4273, 4787, 5273, 5741, 6229]

def c26 : List ℕ :=
  [107, 433, 809, 1193, 1601, 2029, 2459, 2903, 3373, 3833, 4283, 4789, 5279, 5743, 6247]

def c27 : List ℕ :=
  [109, 439, 811, 1201, 1607, 2039, 2467, 2909, 3389, 3847, 4289, 4793, 5281, 5749, 6257]

def c28 : List ℕ :=
  [113, 443, 821, 1213, 1609, 2053, 2473, 2917, 3391, 3851, 4297, 4799, 5297, 5779, 6263]

def c29 : List ℕ :=
  [127, 449, 823, 1217, 1613, 2063, 2477, 2927, 3407, 3853, 4327, 4801, 5303, 5783, 6269]

def c30 : List ℕ :=
  [131, 457, 827, 1223, 1619, 2069, 2503, 2939, 3413, 3863, 4337, 4813, 5309, 5791, 6271]

def c31 : List ℕ :=
  [137, 461, 829, 1229, 1621, 2081, 2521, 2953, 3433, 3877, 4339, 4817, 5323, 5801, 6277]

def c32 : List ℕ :=
  [139, 463, 839, 1231, 1627, 2083, 2531, 2957, 3449, 3881, 4349, 4831, 5333, 5807, 6287]

def c33 : List ℕ :=
  [149, 467, 853, 1237, 1637, 2087, 2539, 2963, 3457, 3889, 4357, 4861, 5347, 5813, 6299]

def c34 : List ℕ :=
  [151, 479, 857, 1249, 1657, 2089, 2543, 2969, 3461, 3907, 4363, 4871, 5351, 5821, 6301]

def c35 : List ℕ :=
  [157, 487, 859, 1259, 1663, 2099, 2549, 2971, 3463, 3911, 4373, 4877, 5381, 5827, 6311]

def c36 : List ℕ :=
  [163, 491, 863, 1277, 1667, 2111, 2551, 2999, 3467, 3917, 4391, 4889, 5387, 5839, 6317]

def c37 : List ℕ :=
  [167, 499, 877, 1279, 1669, 2113, 2557, 3001, 3469, 3919, 4397, 4903, 5393, 5843, 6323]

def c38 : List ℕ :=
  [173, 503, 881, 1283, 1693, 2129, 2579, 3011, 3491, 3923, 4409, 4909, 5399, 5849, 6329]

def c39 : List ℕ :=
  [179, 509, 883, 1289, 1697, 2131, 2591, 3019, 3499, 3929, 4421, 4919, 5407, 5851, 6337]

def c40 : List ℕ :=
  [181, 521, 887, 1291, 1699, 2137, 2593, 3023, 3511, 3931, 4423, 4931, 5413, 5857, 6343]

def c41 : List ℕ :=
  [191, 523, 907, 1297, 1709, 2141, 2609, 3037, 3517, 3943, 4441, 4933, 5417, 5861, 6353]

def c42 : List ℕ :=
  [193, 541, 911, 1301, 1721, 2143, 2617, 3041, 3527, 3947, 4447, 4937, 5419, 5867, 6359]

def c43 : List ℕ :=
  [197, 547, 919, 1303, 1723, 2153, 2621, 3049, 3529, 3967, 4451, 4943, 5431, 5869, 6361]

def c44 : List ℕ :=
  [199, 557, 929, 1307, 1733, 2161, 2633, 3061, 3533, 3989, 4457, 4951, 5437, 5879, 6367]

def c45 : List ℕ :=
  [211, 563, 937, 1319, 1741, 2179, 2647, 3067, 3539, 4001, 4463, 4957, 5441, 5881, 6373]

def c46 : List ℕ :=
  [223, 569, 941, 1321, 1747, 2203, 2657, 3079, 3541, 4003, 4481, 4967, 5443, 5897, 6379]

def c47 : List ℕ :=
  [227, 571, 947, 1327, 1753, 2207, 2659, 3083, 3547, 4007, 4483, 4969, 5449, 5903, 6389]

def c48 : List ℕ :=
  [229, 577, 953, 1361, 1759, 2213, 2663, 3089, 3557, 4013, 4493, 4973, 5471, 5923, 6397]

def c49 : List ℕ :=
  [233, 587, 967, 1367, 1777, 2221, 2671, 3109, 3559, 4019, 4507, 4987, 5477, 5927, 6421]

def c50 : List ℕ :=
  [239, 593, 971, 1373, 1783, 2237, 2677, 3119, 3571, 4021, 4513, 4993, 5479, 5939, 6427]

def c51 : List ℕ :=
  [241, 599, 977, 1381, 1787, 2239, 2683, 3121, 3581, 4027, 4517, 4999, 5483, 5953, 6449]

def c52 : List ℕ :=
  [251, 601, 983, 1399, 1789, 2243, 2687, 3137, 3583, 4049, 4519, 5003, 5501, 5981, 6451]

def c53 : List ℕ :=
  [257, 607, 991, 1409, 1801, 2251, 2689, 3163, 3593, 4051, 4523, 5009, 5503, 5987, 6469]

def c54 : List ℕ :=
  [263, 613, 997, 1423, 1811, 2267, 2693, 3167, 3607, 4057, 4547, 5011, 5507, 6007, 6473]

def c55 : List ℕ :=
  [269, 617, 1009, 1427, 1823, 2269, 2699, 3169, 3613, 4073, 4549, 5021, 5519, 6011, 6481]

def L : List ℕ :=
  c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9 ++ c10 ++ c11 ++ c12 ++ c13 ++ c14 ++ c15 ++ c16 ++ c17 ++ c18 ++ c19 ++ c20 ++ c21 ++ c22 ++ c23 ++ c24 ++ c25 ++ c26 ++ c27 ++ c28 ++ c29 ++ c30 ++ c31 ++ c32 ++ c33 ++ c34 ++ c35 ++ c36 ++ c37 ++ c38 ++ c39 ++ c40 ++ c41 ++ c42 ++ c43 ++ c44 ++ c45 ++ c46 ++ c47 ++ c48 ++ c49 ++ c50 ++ c51 ++ c52 ++ c53 ++ c54 ++ c55

/-- The elimination order. -/
def ord : List ℕ :=
  [131, 157, 167, 173, 199, 223, 233, 241, 271, 293, 317, 353, 383, 389, 401, 409, 419, 421,
    443, 457, 467, 487, 491, 503, 523, 541, 563, 569, 599, 601, 607, 613, 619, 641, 659, 661,
    673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 773, 797, 821, 823,
    827, 839, 857, 859, 863, 881, 883, 887, 907, 911, 929, 937, 977, 983, 997, 1009, 1013,
    1019, 1021, 1039, 1051, 1061, 1063, 1087, 1091, 1093, 1097, 1117, 1163, 1171, 1181, 1187,
    1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1283, 1289, 1291, 1297,
    1301, 1307, 1319, 1321, 1361, 1373, 1381, 1409, 1423, 1427, 1429, 1433, 1447, 1471, 1481,
    1483, 1487, 1489, 1493, 1499, 1523, 1531, 1549, 1559, 1579, 1583, 1597, 1601, 1607, 1609,
    1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1709, 1723, 1733, 1741,
    1747, 1753, 1759, 1777, 1787, 1801, 1811, 1823, 1831, 1847, 1861, 1871, 1877, 1879, 1889,
    1901, 1907, 1931, 1933, 1949, 1951, 1973, 1993, 1997, 2003, 2011, 2027, 2029, 2053, 2063,
    2069, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2137, 2141, 2143, 2153, 2161, 2179, 2203,
    2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2309, 2311, 2333,
    2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2399, 2411, 2417, 2423, 2437, 2441,
    2447, 2467, 2477, 2503, 2531, 2539, 2543, 2549, 2551, 2579, 2591, 2593, 2617, 2621, 2633,
    2647, 2657, 2659, 2663, 2677, 2683, 2687, 2689, 2693, 2707, 2711, 2719, 2729, 2731, 2741,
    2753, 2767, 2777, 2789, 2791, 2797, 2803, 2833, 2837, 2843, 2861, 2879, 2887, 2897, 2903,
    2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3011, 3023, 3041, 3049, 3061,
    3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3209,
    3217, 3221, 3251, 3257, 3259, 3271, 3299, 3301, 3307, 3319, 3323, 3329, 3331, 3343, 3347,
    3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3469, 3491, 3499,
    3511, 3517, 3529, 3533, 3547, 3557, 3559, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631,
    3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761,
    3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3881, 3889,
    3907, 3911, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019,
    4021, 4027, 4049, 4051, 4057, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153,
    4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271,
    4273, 4289, 4297, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4441, 4447,
    4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4567, 4583,
    4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4663, 4673, 4679, 4691, 4703, 4721,
    4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4801, 4813, 4817, 4831, 4861, 4871, 4877,
    4889, 4919, 4931, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009,
    5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5107, 5113, 5119, 5147, 5153, 5167,
    5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5279, 5281, 5297, 5303, 5309,
    5323, 5333, 5347, 5351, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443,
    5449, 5471, 5477, 5479, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573,
    5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5669, 5683, 5689, 5693, 5701, 5717,
    5737, 5741, 5779, 5783, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861,
    5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011, 6029,
    6037, 6043, 6047, 6053, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6143, 6151, 6163,
    6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6271, 6299, 6301, 6311,
    6323, 6329, 6337, 6343, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451,
    6469, 6473, 6481, 6491, 41, 53, 71, 73, 89, 97, 101, 127, 137, 151, 179, 197, 227, 229,
    251, 257, 269, 281, 283, 307, 311, 331, 337, 349, 367, 373, 433, 449, 461, 463, 479, 509,
    521, 547, 557, 571, 577, 587, 593, 617, 631, 643, 769, 787, 811, 829, 853, 941, 947, 953,
    1031, 1033, 1103, 1123, 1129, 1151, 1279, 1303, 1327, 1367, 1399, 1451, 1453, 1459, 1543,
    1553, 1567, 1783, 1789, 1867, 1873, 1979, 1987, 1999, 2017, 2081, 2131, 2207, 2297, 2389,
    2393, 2459, 2473, 2521, 2557, 2671, 2699, 2713, 2749, 2851, 2857, 3001, 3019, 3037, 3203,
    3229, 3253, 3313, 3359, 3527, 3539, 3877, 3917, 4327, 4423, 4793, 4799, 4903, 4933, 5099,
    5101, 5273, 5483, 5743, 5749, 5791, 6067, 6133, 6269, 6277, 6287, 6317, 6353, 17, 19, 31,
    43, 61, 67, 79, 83, 107, 109, 149, 163, 181, 191, 193, 211, 239, 263, 277, 313, 347, 379,
    397, 431, 439, 499, 647, 653, 809, 919, 967, 971, 991, 1049, 1069, 1109, 1153, 1439,
    1511, 1571, 1699, 1721, 1913, 2039, 2609, 2801, 2819, 3541, 3571, 4073, 4283, 4561, 4657,
    4909, 5381, 5659, 5711, 5, 7, 11, 13, 23, 29, 37, 47, 59, 103, 113, 139, 359, 877, 3467, 3]

/-- Twice the product of `L`. -/
def M : ℕ :=
  225478217700343747307065748662565988616639771927961151573304850736357789415399404142574225645356627034478349260904724460179688648907244260109329187610558271727626307961862873072588325861358503107188404580748202530873187179221300089586154039613392261735311948505330057844213578748960051454166431066632190075022730571631331983989319091285719359659687924730926961488135759575105109815357107421072269927787361659635047963062326163948365184950008904916952452407371589742377614743382317283934815274215864351477072113282910863438902599886885786954729639343434663697169819445828712408246953337782301743849514746784965876675929012528707103662163270014783035551860629407814426271848264081181084958182161311699856705004016715665816706045359961752992091889184083692200567577171015575205257006791322918333739453707092166429417026146719794709935315751636341249385964195573657472658483666952450296625652818704463632088698256488896182061240335188357314520964214095636981638416742155563964408981509231691206764381980592060633277755108461108292064220003666013653944955435435581470589571128208863904714489880000817847696908018774295400712926573591172329150360127354607954433071093074055412463312794204759434332658009521838730266379926678418543420992535817644582522617836306001232503088157946978595853634291558265178144941937411159256778973041113285694531738171662903389813489603924204061842400839496868093833882515514183159593791434829206892591542292026774386092879245654211106915633441969785123679033411638497918799980486337693575405925293482418858039100979982454862655728565755927986825766110463535418319971064968417657171005807132615505928388666072091939921549683798766273321871059993796535109755361623499722841343530830392813315758999541387587965822395400617459336811931762397332953077624657754072738092631482554659771398650058438486380555354901127803936203922702469120767943056919560675345386302828673362106164465487629199692061132268988532807111304309281310172150875307459496197005322516189742446942465238217037221507704312972045067091655637095340865137098913452230034534334997266246661315182284021586916712869011124032986235053807392491795565289137095010020879070950563678765313020261152326440620284547988409326832962962246926426445040933828239903681930555320919736951895301460610235321440376271584026772512749430128842115724940044173160250602173807943377074325987703371192556020483106492051585222416373804906037618382608732070358200713053481845824491274720731331825520473351772524715607994289667918526720714009100848712805164817472082388342668397929455822735772648052533102951906741179856609152362737914749384856164113183514265799893417079417867662514878313506242156597092085667879979538398713305253654952939390635563347015748161800816435929427561000706530459999428139412053950557604881747816070

/-- Strip all factors shared with `M`. -/
def strip : ℕ → ℕ → ℕ
  | 0, n => n
  | k+1, n => if Nat.gcd n M = 1 then n else strip k (n / Nat.gcd n M)

def pairN (p n : ℕ) : Bool :=
  (decide (1 < strip 8 n) && n % strip 8 n == 0 && Nat.gcd (strip 8 n) M == 1) ||
    L.any (fun q => n % q == 0 && decide (ord.idxOf q < ord.idxOf p))

def pairOK (p r : ℕ) : Bool := pairN p ((p ^ r - 1) / (p - 1))

theorem chk0 : (c0.all fun p => L.all fun r => pairOK p r) = true := by
  decide +kernel

theorem chk1 : (c1.all fun p => L.all fun r => pairOK p r) = true := by
  decide +kernel

theorem chk2 : (c2.all fun p => L.all fun r => pairOK p r) = true := by
  decide +kernel

theorem chk3 : (c3.all fun p => L.all fun r => pairOK p r) = true := by
  decide +kernel

theorem chk4 : (c4.all fun p => L.all fun r => pairOK p r) = true := by
  decide +kernel

theorem chk5 : (c5.all fun p => L.all fun r => pairOK p r) = true := by
  decide +kernel

theorem chk6 : (c6.all fun p => L.all fun r => pairOK p r) = true := by
  decide +kernel

theorem chk7 : (c7.all fun p => L.all fun r => pairOK p r) = true := by
  decide +kernel

theorem chk8 : (c8.all fun p => L.all fun r => pairOK p r) = true := by
  decide +kernel

theorem chk9 : (c9.all fun p => L.all fun r => pairOK p r) = true := by
  decide +kernel

theorem chk10 : (c10.all fun p => L.all fun r => pairOK p r) = true := by
  decide +kernel

theorem chk11 : (c11.all fun p => L.all fun r => pairOK p r) = true := by
  decide +kernel

theorem chk12 : (c12.all fun p => L.all fun r => pairOK p r) = true := by
  decide +kernel

theorem chk13 : (c13.all fun p => L.all fun r => pairOK p r) = true := by
  decide +kernel

theorem chk14 : (c14.all fun p => L.all fun r => pairOK p r) = true := by
  decide +kernel

theorem chk15 : (c15.all fun p => L.all fun r => pairOK p r) = true := by
  decide +kernel

theorem chk16 : (c16.all fun p => L.all fun r => pairOK p r) = true := by
  decide +kernel

theorem chk17 : (c17.all fun p => L.all fun r => pairOK p r) = true := by
  decide +kernel

theorem chk18 : (c18.all fun p => L.all fun r => pairOK p r) = true := by
  decide +kernel

theorem chk19 : (c19.all fun p => L.all fun r => pairOK p r) = true := by
  decide +kernel

theorem chk20 : (c20.all fun p => L.all fun r => pairOK p r) = true := by
  decide +kernel

theorem chk21 : (c21.all fun p => L.all fun r => pairOK p r) = true := by
  decide +kernel

theorem chk22 : (c22.all fun p => L.all fun r => pairOK p r) = true := by
  decide +kernel

theorem chk23 : (c23.all fun p => L.all fun r => pairOK p r) = true := by
  decide +kernel

theorem chk24 : (c24.all fun p => L.all fun r => pairOK p r) = true := by
  decide +kernel

theorem chk25 : (c25.all fun p => L.all fun r => pairOK p r) = true := by
  decide +kernel

theorem chk26 : (c26.all fun p => L.all fun r => pairOK p r) = true := by
  decide +kernel

theorem chk27 : (c27.all fun p => L.all fun r => pairOK p r) = true := by
  decide +kernel

theorem chk28 : (c28.all fun p => L.all fun r => pairOK p r) = true := by
  decide +kernel

theorem chk29 : (c29.all fun p => L.all fun r => pairOK p r) = true := by
  decide +kernel

theorem chk30 : (c30.all fun p => L.all fun r => pairOK p r) = true := by
  decide +kernel

theorem chk31 : (c31.all fun p => L.all fun r => pairOK p r) = true := by
  decide +kernel

theorem chk32 : (c32.all fun p => L.all fun r => pairOK p r) = true := by
  decide +kernel

theorem chk33 : (c33.all fun p => L.all fun r => pairOK p r) = true := by
  decide +kernel

theorem chk34 : (c34.all fun p => L.all fun r => pairOK p r) = true := by
  decide +kernel

theorem chk35 : (c35.all fun p => L.all fun r => pairOK p r) = true := by
  decide +kernel

theorem chk36 : (c36.all fun p => L.all fun r => pairOK p r) = true := by
  decide +kernel

theorem chk37 : (c37.all fun p => L.all fun r => pairOK p r) = true := by
  decide +kernel

theorem chk38 : (c38.all fun p => L.all fun r => pairOK p r) = true := by
  decide +kernel

theorem chk39 : (c39.all fun p => L.all fun r => pairOK p r) = true := by
  decide +kernel

theorem chk40 : (c40.all fun p => L.all fun r => pairOK p r) = true := by
  decide +kernel

theorem chk41 : (c41.all fun p => L.all fun r => pairOK p r) = true := by
  decide +kernel

theorem chk42 : (c42.all fun p => L.all fun r => pairOK p r) = true := by
  decide +kernel

theorem chk43 : (c43.all fun p => L.all fun r => pairOK p r) = true := by
  decide +kernel

theorem chk44 : (c44.all fun p => L.all fun r => pairOK p r) = true := by
  decide +kernel

theorem chk45 : (c45.all fun p => L.all fun r => pairOK p r) = true := by
  decide +kernel

theorem chk46 : (c46.all fun p => L.all fun r => pairOK p r) = true := by
  decide +kernel

theorem chk47 : (c47.all fun p => L.all fun r => pairOK p r) = true := by
  decide +kernel

theorem chk48 : (c48.all fun p => L.all fun r => pairOK p r) = true := by
  decide +kernel

theorem chk49 : (c49.all fun p => L.all fun r => pairOK p r) = true := by
  decide +kernel

theorem chk50 : (c50.all fun p => L.all fun r => pairOK p r) = true := by
  decide +kernel

theorem chk51 : (c51.all fun p => L.all fun r => pairOK p r) = true := by
  decide +kernel

theorem chk52 : (c52.all fun p => L.all fun r => pairOK p r) = true := by
  decide +kernel

theorem chk53 : (c53.all fun p => L.all fun r => pairOK p r) = true := by
  decide +kernel

theorem chk54 : (c54.all fun p => L.all fun r => pairOK p r) = true := by
  decide +kernel

theorem chk55 : (c55.all fun p => L.all fun r => pairOK p r) = true := by
  decide +kernel

lemma all_app {f : ℕ → Bool} {a b : List ℕ} (ha : a.all f = true) (hb : b.all f = true) :
    (a ++ b).all f = true := by
  simp only [List.all_append, ha, hb, Bool.and_self]

theorem check_pairs : (L.all fun p => L.all fun r => pairOK p r) = true := by
  show (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9 ++ c10 ++ c11 ++ c12 ++ c13 ++ c14 ++ c15 ++ c16 ++ c17 ++ c18 ++ c19 ++ c20 ++ c21 ++ c22 ++ c23 ++ c24 ++ c25 ++ c26 ++ c27 ++ c28 ++ c29 ++ c30 ++ c31 ++ c32 ++ c33 ++ c34 ++ c35 ++ c36 ++ c37 ++ c38 ++ c39 ++ c40 ++ c41 ++ c42 ++ c43 ++ c44 ++ c45 ++ c46 ++ c47 ++ c48 ++ c49 ++ c50 ++ c51 ++ c52 ++ c53 ++ c54 ++ c55).all (fun p => L.all fun r => pairOK p r) = true
  exact (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app chk0 chk1) chk2) chk3) chk4) chk5) chk6) chk7) chk8) chk9) chk10) chk11) chk12) chk13) chk14) chk15) chk16) chk17) chk18) chk19) chk20) chk21) chk22) chk23) chk24) chk25) chk26) chk27) chk28) chk29) chk30) chk31) chk32) chk33) chk34) chk35) chk36) chk37) chk38) chk39) chk40) chk41) chk42) chk43) chk44) chk45) chk46) chk47) chk48) chk49) chk50) chk51) chk52) chk53) chk54) chk55)

theorem check_L : (L.all fun q => decide (q < 6724) && isQ q && M % q == 0) = true := by
  decide +kernel

theorem check_complete :
    ((List.range 6501).all fun p => !isQ p || decide (p < 3) || L.contains p) = true := by
  decide +kernel

lemma mem_L {p : ℕ} (hp : p.Prime) (h2 : 2 < p) (hX : p ≤ 6500) : p ∈ L := by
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

lemma pair_wit {p r : ℕ} (hp : p ∈ L) (hr : r ∈ L) :
    ∃ q : ℕ, q.Prime ∧ q ∣ (p ^ r - 1) / (p - 1) ∧ (6500 < q ∨ ord.idxOf q < ord.idxOf p) := by
  have h := check_pairs
  rw [List.all_eq_true] at h
  have h' := h p hp
  rw [List.all_eq_true] at h'
  have h'' := h' r hr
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

theorem finite_range : ∀ P : ℕ, 6000 < P → P ≤ 6500 → ∀ S : Finset ℕ, S.Nonempty →
    (∀ p ∈ S, p.Prime ∧ 2 < p ∧ p ≤ P) →
    ∃ p ∈ S, ∀ r : ℕ, r.Prime → 2 < r → r < P →
      ∃ q : ℕ, q.Prime ∧ q ∣ (∑ i ∈ Finset.range r, p^i) ∧ (P < q ∨ q ∉ S) := by
  intro P hP14 hPX S hS hSp
  obtain ⟨p, hpS, hmin⟩ := S.exists_min_image (fun x => ord.idxOf x) hS
  obtain ⟨hp, hp2, hpP⟩ := hSp p hpS
  refine ⟨p, hpS, fun r hr hr2 hrP => ?_⟩
  obtain ⟨q, hq, hqd, hqc⟩ := pair_wit (mem_L hp hp2 (by omega)) (mem_L hr hr2 (by omega))
  refine ⟨q, hq, ?_, ?_⟩
  · rw [Nat.geomSum_eq hp.two_le]
    exact hqd
  · rcases hqc with h | h
    · exact Or.inl (by omega)
    · right
      intro hqS
      have := hmin q hqS
      omega

end OMA.P_mse_3534503_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mse_3534503_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  fun P hP hPX => OMA.P_mse_3534503_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2.finite_range P hP hPX
