import OMAReductions.R_mse_3534503_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Kernel-checked range 7001 to 7500 for the stuck prime set step, short lengths

One elimination order of the odd primes up to 7500 works for every bound up to 7500. Each
geometric sum of odd prime length `r` with `2r < 7500` either has a prime factor above 7500,
found by stripping all factors shared with twice the product of the odd primes up to 7500, or
has a prime factor earlier in the order. The kernel checks every pair, in 60 chunks.
-/

namespace OMA.P_mse_3534503_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

/-- Trial division up to `86`, exact below `7569`. -/
def isQ (q : ℕ) : Bool :=
  decide (2 ≤ q) && (List.range 87).all (fun d => decide (d < 2) || decide (q < d * d) || q % d != 0)

lemma isQ_iff {q : ℕ} (hq : q < 7569) : isQ q = true ↔ q.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [isQ, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm hms hdvd => ?_⟩
    have hmm : m * m ≤ q := Nat.le_sqrt.mp hms
    have hmB : m < 87 := by nlinarith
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

/-- The odd primes up to `7500`, in chunks. -/
def c0 : List ℕ :=
  [3, 293, 673, 1091, 1531, 1997, 2441, 2917, 3449, 3917, 4423, 4951, 5471, 5981, 6491, 7013]

def c1 : List ℕ :=
  [5, 307, 677, 1093, 1543, 1999, 2447, 2927, 3457, 3919, 4441, 4957, 5477, 5987, 6521, 7019]

def c2 : List ℕ :=
  [7, 311, 683, 1097, 1549, 2003, 2459, 2939, 3461, 3923, 4447, 4967, 5479, 6007, 6529, 7027]

def c3 : List ℕ :=
  [11, 313, 691, 1103, 1553, 2011, 2467, 2953, 3463, 3929, 4451, 4969, 5483, 6011, 6547, 7039]

def c4 : List ℕ :=
  [13, 317, 701, 1109, 1559, 2017, 2473, 2957, 3467, 3931, 4457, 4973, 5501, 6029, 6551, 7043]

def c5 : List ℕ :=
  [17, 331, 709, 1117, 1567, 2027, 2477, 2963, 3469, 3943, 4463, 4987, 5503, 6037, 6553, 7057]

def c6 : List ℕ :=
  [19, 337, 719, 1123, 1571, 2029, 2503, 2969, 3491, 3947, 4481, 4993, 5507, 6043, 6563, 7069]

def c7 : List ℕ :=
  [23, 347, 727, 1129, 1579, 2039, 2521, 2971, 3499, 3967, 4483, 4999, 5519, 6047, 6569, 7079]

def c8 : List ℕ :=
  [29, 349, 733, 1151, 1583, 2053, 2531, 2999, 3511, 3989, 4493, 5003, 5521, 6053, 6571, 7103]

def c9 : List ℕ :=
  [31, 353, 739, 1153, 1597, 2063, 2539, 3001, 3517, 4001, 4507, 5009, 5527, 6067, 6577, 7109]

def c10 : List ℕ :=
  [37, 359, 743, 1163, 1601, 2069, 2543, 3011, 3527, 4003, 4513, 5011, 5531, 6073, 6581, 7121]

def c11 : List ℕ :=
  [41, 367, 751, 1171, 1607, 2081, 2549, 3019, 3529, 4007, 4517, 5021, 5557, 6079, 6599, 7127]

def c12 : List ℕ :=
  [43, 373, 757, 1181, 1609, 2083, 2551, 3023, 3533, 4013, 4519, 5023, 5563, 6089, 6607, 7129]

def c13 : List ℕ :=
  [47, 379, 761, 1187, 1613, 2087, 2557, 3037, 3539, 4019, 4523, 5039, 5569, 6091, 6619, 7151]

def c14 : List ℕ :=
  [53, 383, 769, 1193, 1619, 2089, 2579, 3041, 3541, 4021, 4547, 5051, 5573, 6101, 6637, 7159]

def c15 : List ℕ :=
  [59, 389, 773, 1201, 1621, 2099, 2591, 3049, 3547, 4027, 4549, 5059, 5581, 6113, 6653, 7177]

def c16 : List ℕ :=
  [61, 397, 787, 1213, 1627, 2111, 2593, 3061, 3557, 4049, 4561, 5077, 5591, 6121, 6659, 7187]

def c17 : List ℕ :=
  [67, 401, 797, 1217, 1637, 2113, 2609, 3067, 3559, 4051, 4567, 5081, 5623, 6131, 6661, 7193]

def c18 : List ℕ :=
  [71, 409, 809, 1223, 1657, 2129, 2617, 3079, 3571, 4057, 4583, 5087, 5639, 6133, 6673, 7207]

def c19 : List ℕ :=
  [73, 419, 811, 1229, 1663, 2131, 2621, 3083, 3581, 4073, 4591, 5099, 5641, 6143, 6679, 7211]

def c20 : List ℕ :=
  [79, 421, 821, 1231, 1667, 2137, 2633, 3089, 3583, 4079, 4597, 5101, 5647, 6151, 6689, 7213]

def c21 : List ℕ :=
  [83, 431, 823, 1237, 1669, 2141, 2647, 3109, 3593, 4091, 4603, 5107, 5651, 6163, 6691, 7219]

def c22 : List ℕ :=
  [89, 433, 827, 1249, 1693, 2143, 2657, 3119, 3607, 4093, 4621, 5113, 5653, 6173, 6701, 7229]

def c23 : List ℕ :=
  [97, 439, 829, 1259, 1697, 2153, 2659, 3121, 3613, 4099, 4637, 5119, 5657, 6197, 6703, 7237]

def c24 : List ℕ :=
  [101, 443, 839, 1277, 1699, 2161, 2663, 3137, 3617, 4111, 4639, 5147, 5659, 6199, 6709,
    7243]

def c25 : List ℕ :=
  [103, 449, 853, 1279, 1709, 2179, 2671, 3163, 3623, 4127, 4643, 5153, 5669, 6203, 6719,
    7247]

def c26 : List ℕ :=
  [107, 457, 857, 1283, 1721, 2203, 2677, 3167, 3631, 4129, 4649, 5167, 5683, 6211, 6733,
    7253]

def c27 : List ℕ :=
  [109, 461, 859, 1289, 1723, 2207, 2683, 3169, 3637, 4133, 4651, 5171, 5689, 6217, 6737,
    7283]

def c28 : List ℕ :=
  [113, 463, 863, 1291, 1733, 2213, 2687, 3181, 3643, 4139, 4657, 5179, 5693, 6221, 6761,
    7297]

def c29 : List ℕ :=
  [127, 467, 877, 1297, 1741, 2221, 2689, 3187, 3659, 4153, 4663, 5189, 5701, 6229, 6763,
    7307]

def c30 : List ℕ :=
  [131, 479, 881, 1301, 1747, 2237, 2693, 3191, 3671, 4157, 4673, 5197, 5711, 6247, 6779,
    7309]

def c31 : List ℕ :=
  [137, 487, 883, 1303, 1753, 2239, 2699, 3203, 3673, 4159, 4679, 5209, 5717, 6257, 6781,
    7321]

def c32 : List ℕ :=
  [139, 491, 887, 1307, 1759, 2243, 2707, 3209, 3677, 4177, 4691, 5227, 5737, 6263, 6791,
    7331]

def c33 : List ℕ :=
  [149, 499, 907, 1319, 1777, 2251, 2711, 3217, 3691, 4201, 4703, 5231, 5741, 6269, 6793,
    7333]

def c34 : List ℕ :=
  [151, 503, 911, 1321, 1783, 2267, 2713, 3221, 3697, 4211, 4721, 5233, 5743, 6271, 6803,
    7349]

def c35 : List ℕ :=
  [157, 509, 919, 1327, 1787, 2269, 2719, 3229, 3701, 4217, 4723, 5237, 5749, 6277, 6823,
    7351]

def c36 : List ℕ :=
  [163, 521, 929, 1361, 1789, 2273, 2729, 3251, 3709, 4219, 4729, 5261, 5779, 6287, 6827,
    7369]

def c37 : List ℕ :=
  [167, 523, 937, 1367, 1801, 2281, 2731, 3253, 3719, 4229, 4733, 5273, 5783, 6299, 6829,
    7393]

def c38 : List ℕ :=
  [173, 541, 941, 1373, 1811, 2287, 2741, 3257, 3727, 4231, 4751, 5279, 5791, 6301, 6833,
    7411]

def c39 : List ℕ :=
  [179, 547, 947, 1381, 1823, 2293, 2749, 3259, 3733, 4241, 4759, 5281, 5801, 6311, 6841,
    7417]

def c40 : List ℕ :=
  [181, 557, 953, 1399, 1831, 2297, 2753, 3271, 3739, 4243, 4783, 5297, 5807, 6317, 6857,
    7433]

def c41 : List ℕ :=
  [191, 563, 967, 1409, 1847, 2309, 2767, 3299, 3761, 4253, 4787, 5303, 5813, 6323, 6863,
    7451]

def c42 : List ℕ :=
  [193, 569, 971, 1423, 1861, 2311, 2777, 3301, 3767, 4259, 4789, 5309, 5821, 6329, 6869,
    7457]

def c43 : List ℕ :=
  [197, 571, 977, 1427, 1867, 2333, 2789, 3307, 3769, 4261, 4793, 5323, 5827, 6337, 6871,
    7459]

def c44 : List ℕ :=
  [199, 577, 983, 1429, 1871, 2339, 2791, 3313, 3779, 4271, 4799, 5333, 5839, 6343, 6883,
    7477]

def c45 : List ℕ :=
  [211, 587, 991, 1433, 1873, 2341, 2797, 3319, 3793, 4273, 4801, 5347, 5843, 6353, 6899,
    7481]

def c46 : List ℕ :=
  [223, 593, 997, 1439, 1877, 2347, 2801, 3323, 3797, 4283, 4813, 5351, 5849, 6359, 6907,
    7487]

def c47 : List ℕ :=
  [227, 599, 1009, 1447, 1879, 2351, 2803, 3329, 3803, 4289, 4817, 5381, 5851, 6361, 6911,
    7489]

def c48 : List ℕ :=
  [229, 601, 1013, 1451, 1889, 2357, 2819, 3331, 3821, 4297, 4831, 5387, 5857, 6367, 6917,
    7499]

def c49 : List ℕ :=
  [233, 607, 1019, 1453, 1901, 2371, 2833, 3343, 3823, 4327, 4861, 5393, 5861, 6373, 6947]

def c50 : List ℕ :=
  [239, 613, 1021, 1459, 1907, 2377, 2837, 3347, 3833, 4337, 4871, 5399, 5867, 6379, 6949]

def c51 : List ℕ :=
  [241, 617, 1031, 1471, 1913, 2381, 2843, 3359, 3847, 4339, 4877, 5407, 5869, 6389, 6959]

def c52 : List ℕ :=
  [251, 619, 1033, 1481, 1931, 2383, 2851, 3361, 3851, 4349, 4889, 5413, 5879, 6397, 6961]

def c53 : List ℕ :=
  [257, 631, 1039, 1483, 1933, 2389, 2857, 3371, 3853, 4357, 4903, 5417, 5881, 6421, 6967]

def c54 : List ℕ :=
  [263, 641, 1049, 1487, 1949, 2393, 2861, 3373, 3863, 4363, 4909, 5419, 5897, 6427, 6971]

def c55 : List ℕ :=
  [269, 643, 1051, 1489, 1951, 2399, 2879, 3389, 3877, 4373, 4919, 5431, 5903, 6449, 6977]

def c56 : List ℕ :=
  [271, 647, 1061, 1493, 1973, 2411, 2887, 3391, 3881, 4391, 4931, 5437, 5923, 6451, 6983]

def c57 : List ℕ :=
  [277, 653, 1063, 1499, 1979, 2417, 2897, 3407, 3889, 4397, 4933, 5441, 5927, 6469, 6991]

def c58 : List ℕ :=
  [281, 659, 1069, 1511, 1987, 2423, 2903, 3413, 3907, 4409, 4937, 5443, 5939, 6473, 6997]

def c59 : List ℕ :=
  [283, 661, 1087, 1523, 1993, 2437, 2909, 3433, 3911, 4421, 4943, 5449, 5953, 6481, 7001]

def L : List ℕ :=
  c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9 ++ c10 ++ c11 ++ c12 ++ c13 ++ c14 ++ c15 ++ c16 ++ c17 ++ c18 ++ c19 ++ c20 ++ c21 ++ c22 ++ c23 ++ c24 ++ c25 ++ c26 ++ c27 ++ c28 ++ c29 ++ c30 ++ c31 ++ c32 ++ c33 ++ c34 ++ c35 ++ c36 ++ c37 ++ c38 ++ c39 ++ c40 ++ c41 ++ c42 ++ c43 ++ c44 ++ c45 ++ c46 ++ c47 ++ c48 ++ c49 ++ c50 ++ c51 ++ c52 ++ c53 ++ c54 ++ c55 ++ c56 ++ c57 ++ c58 ++ c59

/-- The elimination order. -/
def ord : List ℕ :=
  [131, 157, 167, 173, 199, 223, 233, 241, 271, 293, 317, 383, 389, 401, 409, 419, 421, 443,
    457, 467, 487, 503, 541, 563, 599, 601, 607, 613, 641, 659, 661, 673, 677, 683, 691, 701,
    709, 719, 727, 733, 739, 743, 751, 757, 761, 773, 797, 821, 823, 827, 839, 857, 859, 863,
    881, 883, 887, 907, 911, 929, 937, 977, 983, 997, 1009, 1013, 1019, 1021, 1039, 1051,
    1061, 1063, 1087, 1091, 1093, 1097, 1117, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217,
    1223, 1229, 1231, 1237, 1259, 1277, 1283, 1289, 1291, 1297, 1301, 1307, 1319, 1321, 1361,
    1373, 1409, 1423, 1427, 1429, 1433, 1447, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1523,
    1531, 1549, 1559, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657,
    1663, 1667, 1669, 1693, 1697, 1709, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1787, 1801,
    1811, 1823, 1831, 1847, 1861, 1871, 1877, 1879, 1889, 1901, 1907, 1931, 1933, 1949, 1951,
    1973, 1993, 1997, 2003, 2011, 2027, 2029, 2053, 2063, 2069, 2083, 2087, 2089, 2099, 2111,
    2113, 2129, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2213, 2221, 2237, 2239, 2243, 2251,
    2267, 2269, 2273, 2281, 2287, 2293, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371,
    2377, 2381, 2383, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2467, 2477, 2503, 2531, 2539,
    2543, 2549, 2551, 2579, 2593, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2677, 2683, 2687,
    2689, 2693, 2707, 2711, 2719, 2729, 2731, 2741, 2753, 2767, 2777, 2789, 2791, 2797, 2803,
    2833, 2837, 2843, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2969,
    2971, 2999, 3011, 3023, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137,
    3163, 3167, 3169, 3181, 3187, 3191, 3209, 3217, 3221, 3251, 3257, 3259, 3271, 3299, 3301,
    3307, 3319, 3323, 3329, 3331, 3343, 3347, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433,
    3449, 3457, 3461, 3463, 3469, 3491, 3499, 3511, 3517, 3529, 3533, 3547, 3557, 3559, 3581,
    3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697,
    3701, 3709, 3719, 3727, 3733, 3739, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833,
    3847, 3851, 3853, 3863, 3881, 3889, 3907, 3911, 3919, 3923, 3929, 3931, 3943, 3947, 3967,
    3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4079, 4091, 4093, 4099,
    4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231,
    4241, 4243, 4253, 4259, 4261, 4271, 4273, 4289, 4297, 4337, 4339, 4349, 4357, 4363, 4373,
    4391, 4397, 4409, 4421, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517,
    4519, 4523, 4547, 4549, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651,
    4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4801,
    4813, 4817, 4831, 4861, 4871, 4877, 4889, 4919, 4931, 4937, 4943, 4951, 4957, 4967, 4969,
    4973, 4987, 4993, 4999, 5003, 5009, 5011, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5107,
    5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261,
    5279, 5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351, 5387, 5393, 5399, 5407, 5413, 5417,
    5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5501, 5503, 5507, 5519, 5521, 5527,
    5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5669,
    5683, 5689, 5693, 5701, 5717, 5737, 5741, 5779, 5783, 5801, 5807, 5813, 5821, 5827, 5839,
    5843, 5849, 5851, 5857, 5861, 5867, 5869, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981,
    5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6073, 6079, 6089, 6091, 6101, 6121, 6131,
    6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6271,
    6299, 6301, 6311, 6323, 6329, 6337, 6343, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421,
    6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571,
    6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703,
    6709, 6719, 6733, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841,
    6857, 6863, 6869, 6871, 6883, 6899, 6907, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977,
    6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121,
    7127, 7129, 7159, 7177, 7187, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283,
    7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457,
    7459, 7477, 7481, 7487, 7489, 7499, 41, 53, 71, 73, 89, 97, 127, 137, 151, 179, 197, 227,
    229, 251, 257, 269, 281, 283, 307, 311, 331, 337, 349, 353, 367, 373, 433, 449, 461, 463,
    479, 491, 509, 521, 523, 547, 557, 569, 571, 577, 587, 593, 617, 619, 631, 643, 769, 787,
    811, 829, 853, 941, 947, 953, 1031, 1033, 1103, 1123, 1129, 1151, 1249, 1279, 1303, 1327,
    1367, 1381, 1399, 1451, 1453, 1459, 1543, 1553, 1567, 1783, 1789, 1867, 1873, 1979, 1987,
    1999, 2017, 2081, 2131, 2207, 2297, 2389, 2393, 2459, 2473, 2521, 2557, 2591, 2671, 2699,
    2713, 2749, 2851, 2857, 2963, 3001, 3019, 3037, 3203, 3229, 3253, 3313, 3359, 3527, 3539,
    3761, 3877, 3917, 4327, 4423, 4793, 4799, 4903, 4933, 5021, 5099, 5101, 5273, 5483, 5743,
    5749, 5791, 5879, 6067, 6113, 6133, 6269, 6277, 6287, 6317, 6353, 6911, 7151, 7193, 17,
    19, 31, 43, 61, 67, 79, 83, 101, 107, 109, 149, 163, 181, 191, 193, 211, 239, 263, 277,
    313, 347, 379, 397, 431, 439, 499, 647, 653, 809, 919, 967, 971, 991, 1049, 1069, 1109,
    1153, 1439, 1511, 1571, 1699, 1721, 1913, 2039, 2609, 2801, 2819, 3541, 3571, 4073, 4283,
    4561, 4657, 4909, 5381, 5659, 5711, 6737, 5, 7, 11, 13, 23, 29, 37, 47, 59, 103, 113,
    139, 359, 877, 3467, 3]

/-- Twice the product of `L`. -/
def M : ℕ :=
  3288030090537237995187487915870793705226279145776839967790272585661327828460226453311241770984332922454808141328951031516662480389096665288171928007917449294831222918776094347613185182091307862470705551050580056514471118150045790603528716978735867086353030766205706267407424663336142457542719379665001138588478400118843414288956292605703596737060770253328881907158424999252827949214039833443886441124209927158100331678725503228743855164763626372709119112927981794533071692170840478921990376611476679083206366922652415266121276577597619938453591760644454354765811238027461462143336503504165263505635834455537971868356811315533110302960157890070098211316438997443374519929941513736043890528320586260313070048562041596895170110930143411176900044167799774051153852118792446970154516569398215490530604719347146681206564463604896585997383652893483792092449969018920706363580839080406430465570021817180381906391779229129698473056294553093484808911081448797062834290299595825946717239359705113330443865051878562862014889315613935318446896745635972181136561091159734327181077267872982114919725536102270456447756527041094211400437161628499407484661667148421383091027559281535666331701036149677141258664517229143217338224286396699627143433672195931098514604375025240863880881222262033874215491891842132153150756272597924933248578604755433432854649925623412810882431452044813498661871492700070013252980314026777809828942451935587753069177694531444364498129188256298311372438339193504284957226528120375185863546567355498830249398957882106463766392294329674764733688475730937052430718808923814749970010302486267630872599508756258803355012033649283758941729540612323359744783991176821161768365092635017513573289800158064230075777537366963178917816568483349811882893862701525065297868801848485465050283545561168468292738310154250366349004072017946698362963659474637747715102210543046808024611445750945328543145809008862241804452723713207091275593297679518045221572575210550629259527441521088570912035700056816917670049476646212507296544558648000741461370599145846089215758315311422588142385770547644634464001118526968724275895673125762155223324689010376646656512696331329191809630508862514012432083427807986917546608839069304370457495153281620480920316450695664620235327069103328478794030055013013847076858336759587326881365570528046443941453031840059620267526909303586963337884616546318634488649554921888728025384408896703789515259837147474549450325973539351276667969812111705087213299071263552939303367830700340094069434719959518832454049036825011933726489430780975218274222320201778323605131719768429226701552745854788262775831097946111992202158064697106678437577448386907838573549270859792409295961661341651881235967545894360548794318246604368691920500291262406408389940506459350742164696867885645019381799570023423635190991472136788941664492980999224451341458603429369101661322508707038049263408453195107315540215379931969887779092477304492651527085801444867723300240983600119920682420538959881978860770028340573264753517400955566236245601623391617244403085906891970372785152522043950054859503504282558872910004541112386630696349238109892658106212951377881018036477295181583699569553514152660838274962565465230

/-- Strip all factors shared with `M`. -/
def strip : ℕ → ℕ → ℕ
  | 0, n => n
  | k+1, n => if Nat.gcd n M = 1 then n else strip k (n / Nat.gcd n M)

def pairN (p n : ℕ) : Bool :=
  (decide (1 < strip 8 n) && n % strip 8 n == 0 && Nat.gcd (strip 8 n) M == 1) ||
    L.any (fun q => n % q == 0 && decide (ord.idxOf q < ord.idxOf p))

def pairOK (p r : ℕ) : Bool := pairN p ((p ^ r - 1) / (p - 1))

theorem chk0 : (c0.all fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true := by
  decide +kernel

theorem chk1 : (c1.all fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true := by
  decide +kernel

theorem chk2 : (c2.all fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true := by
  decide +kernel

theorem chk3 : (c3.all fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true := by
  decide +kernel

theorem chk4 : (c4.all fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true := by
  decide +kernel

theorem chk5 : (c5.all fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true := by
  decide +kernel

theorem chk6 : (c6.all fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true := by
  decide +kernel

theorem chk7 : (c7.all fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true := by
  decide +kernel

theorem chk8 : (c8.all fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true := by
  decide +kernel

theorem chk9 : (c9.all fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true := by
  decide +kernel

theorem chk10 : (c10.all fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true := by
  decide +kernel

theorem chk11 : (c11.all fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true := by
  decide +kernel

theorem chk12 : (c12.all fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true := by
  decide +kernel

theorem chk13 : (c13.all fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true := by
  decide +kernel

theorem chk14 : (c14.all fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true := by
  decide +kernel

theorem chk15 : (c15.all fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true := by
  decide +kernel

theorem chk16 : (c16.all fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true := by
  decide +kernel

theorem chk17 : (c17.all fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true := by
  decide +kernel

theorem chk18 : (c18.all fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true := by
  decide +kernel

theorem chk19 : (c19.all fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true := by
  decide +kernel

theorem chk20 : (c20.all fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true := by
  decide +kernel

theorem chk21 : (c21.all fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true := by
  decide +kernel

theorem chk22 : (c22.all fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true := by
  decide +kernel

theorem chk23 : (c23.all fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true := by
  decide +kernel

theorem chk24 : (c24.all fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true := by
  decide +kernel

theorem chk25 : (c25.all fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true := by
  decide +kernel

theorem chk26 : (c26.all fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true := by
  decide +kernel

theorem chk27 : (c27.all fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true := by
  decide +kernel

theorem chk28 : (c28.all fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true := by
  decide +kernel

theorem chk29 : (c29.all fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true := by
  decide +kernel

theorem chk30 : (c30.all fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true := by
  decide +kernel

theorem chk31 : (c31.all fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true := by
  decide +kernel

theorem chk32 : (c32.all fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true := by
  decide +kernel

theorem chk33 : (c33.all fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true := by
  decide +kernel

theorem chk34 : (c34.all fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true := by
  decide +kernel

theorem chk35 : (c35.all fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true := by
  decide +kernel

theorem chk36 : (c36.all fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true := by
  decide +kernel

theorem chk37 : (c37.all fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true := by
  decide +kernel

theorem chk38 : (c38.all fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true := by
  decide +kernel

theorem chk39 : (c39.all fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true := by
  decide +kernel

theorem chk40 : (c40.all fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true := by
  decide +kernel

theorem chk41 : (c41.all fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true := by
  decide +kernel

theorem chk42 : (c42.all fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true := by
  decide +kernel

theorem chk43 : (c43.all fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true := by
  decide +kernel

theorem chk44 : (c44.all fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true := by
  decide +kernel

theorem chk45 : (c45.all fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true := by
  decide +kernel

theorem chk46 : (c46.all fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true := by
  decide +kernel

theorem chk47 : (c47.all fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true := by
  decide +kernel

theorem chk48 : (c48.all fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true := by
  decide +kernel

theorem chk49 : (c49.all fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true := by
  decide +kernel

theorem chk50 : (c50.all fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true := by
  decide +kernel

theorem chk51 : (c51.all fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true := by
  decide +kernel

theorem chk52 : (c52.all fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true := by
  decide +kernel

theorem chk53 : (c53.all fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true := by
  decide +kernel

theorem chk54 : (c54.all fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true := by
  decide +kernel

theorem chk55 : (c55.all fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true := by
  decide +kernel

theorem chk56 : (c56.all fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true := by
  decide +kernel

theorem chk57 : (c57.all fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true := by
  decide +kernel

theorem chk58 : (c58.all fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true := by
  decide +kernel

theorem chk59 : (c59.all fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true := by
  decide +kernel

lemma all_app {f : ℕ → Bool} {a b : List ℕ} (ha : a.all f = true) (hb : b.all f = true) :
    (a ++ b).all f = true := by
  simp only [List.all_append, ha, hb, Bool.and_self]

theorem check_pairs : (L.all fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true := by
  show (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9 ++ c10 ++ c11 ++ c12 ++ c13 ++ c14 ++ c15 ++ c16 ++ c17 ++ c18 ++ c19 ++ c20 ++ c21 ++ c22 ++ c23 ++ c24 ++ c25 ++ c26 ++ c27 ++ c28 ++ c29 ++ c30 ++ c31 ++ c32 ++ c33 ++ c34 ++ c35 ++ c36 ++ c37 ++ c38 ++ c39 ++ c40 ++ c41 ++ c42 ++ c43 ++ c44 ++ c45 ++ c46 ++ c47 ++ c48 ++ c49 ++ c50 ++ c51 ++ c52 ++ c53 ++ c54 ++ c55 ++ c56 ++ c57 ++ c58 ++ c59).all (fun p => L.all fun r => !decide (2 * r < 7500) || pairOK p r) = true
  exact (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app chk0 chk1) chk2) chk3) chk4) chk5) chk6) chk7) chk8) chk9) chk10) chk11) chk12) chk13) chk14) chk15) chk16) chk17) chk18) chk19) chk20) chk21) chk22) chk23) chk24) chk25) chk26) chk27) chk28) chk29) chk30) chk31) chk32) chk33) chk34) chk35) chk36) chk37) chk38) chk39) chk40) chk41) chk42) chk43) chk44) chk45) chk46) chk47) chk48) chk49) chk50) chk51) chk52) chk53) chk54) chk55) chk56) chk57) chk58) chk59)

theorem check_L : (L.all fun q => decide (q < 7569) && isQ q && M % q == 0) = true := by
  decide +kernel

theorem check_complete :
    ((List.range 7501).all fun p => !isQ p || decide (p < 3) || L.contains p) = true := by
  decide +kernel

lemma mem_L {p : ℕ} (hp : p.Prime) (h2 : 2 < p) (hX : p ≤ 7500) : p ∈ L := by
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

lemma pair_wit {p r : ℕ} (hp : p ∈ L) (hr : r ∈ L) (h2r : 2 * r < 7500) :
    ∃ q : ℕ, q.Prime ∧ q ∣ (p ^ r - 1) / (p - 1) ∧ (7500 < q ∨ ord.idxOf q < ord.idxOf p) := by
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

theorem finite_range : ∀ P : ℕ, 7000 < P → P ≤ 7500 → ∀ S : Finset ℕ, S.Nonempty →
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

end OMA.P_mse_3534503_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mse_3534503_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  fun P hP hPX => OMA.P_mse_3534503_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1.finite_range P hP hPX
