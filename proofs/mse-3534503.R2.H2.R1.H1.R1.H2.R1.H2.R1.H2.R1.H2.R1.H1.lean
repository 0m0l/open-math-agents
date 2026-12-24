import OMAReductions.R_mse_3534503_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Kernel-checked range 5001 to 6000 for the stuck prime set step

One elimination order of the odd primes up to 6000 works for every bound up to 6000. Each
geometric sum of odd prime length either has a prime factor above 6000, found by stripping
all factors shared with twice the product of the odd primes up to 6000, or has a prime factor
earlier in the order. The kernel checks every pair, in 48 chunks.
-/

namespace OMA.P_mse_3534503_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

/-- Trial division up to `79`, exact below `6400`. -/
def isQ (q : ℕ) : Bool :=
  decide (2 ≤ q) && (List.range 80).all (fun d => decide (d < 2) || decide (q < d * d) || q % d != 0)

lemma isQ_iff {q : ℕ} (hq : q < 6400) : isQ q = true ↔ q.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [isQ, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm hms hdvd => ?_⟩
    have hmm : m * m ≤ q := Nat.le_sqrt.mp hms
    have hmB : m < 80 := by nlinarith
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

/-- The odd primes up to `6000`, in chunks. -/
def c0 : List ℕ :=
  [3, 229, 521, 839, 1181, 1531, 1889, 2273, 2663, 3023, 3449, 3821, 4219, 4639, 5023, 5471,
    5857]

def c1 : List ℕ :=
  [5, 233, 523, 853, 1187, 1543, 1901, 2281, 2671, 3037, 3457, 3823, 4229, 4643, 5039, 5477,
    5861]

def c2 : List ℕ :=
  [7, 239, 541, 857, 1193, 1549, 1907, 2287, 2677, 3041, 3461, 3833, 4231, 4649, 5051, 5479,
    5867]

def c3 : List ℕ :=
  [11, 241, 547, 859, 1201, 1553, 1913, 2293, 2683, 3049, 3463, 3847, 4241, 4651, 5059,
    5483, 5869]

def c4 : List ℕ :=
  [13, 251, 557, 863, 1213, 1559, 1931, 2297, 2687, 3061, 3467, 3851, 4243, 4657, 5077,
    5501, 5879]

def c5 : List ℕ :=
  [17, 257, 563, 877, 1217, 1567, 1933, 2309, 2689, 3067, 3469, 3853, 4253, 4663, 5081,
    5503, 5881]

def c6 : List ℕ :=
  [19, 263, 569, 881, 1223, 1571, 1949, 2311, 2693, 3079, 3491, 3863, 4259, 4673, 5087,
    5507, 5897]

def c7 : List ℕ :=
  [23, 269, 571, 883, 1229, 1579, 1951, 2333, 2699, 3083, 3499, 3877, 4261, 4679, 5099,
    5519, 5903]

def c8 : List ℕ :=
  [29, 271, 577, 887, 1231, 1583, 1973, 2339, 2707, 3089, 3511, 3881, 4271, 4691, 5101,
    5521, 5923]

def c9 : List ℕ :=
  [31, 277, 587, 907, 1237, 1597, 1979, 2341, 2711, 3109, 3517, 3889, 4273, 4703, 5107,
    5527, 5927]

def c10 : List ℕ :=
  [37, 281, 593, 911, 1249, 1601, 1987, 2347, 2713, 3119, 3527, 3907, 4283, 4721, 5113,
    5531, 5939]

def c11 : List ℕ :=
  [41, 283, 599, 919, 1259, 1607, 1993, 2351, 2719, 3121, 3529, 3911, 4289, 4723, 5119,
    5557, 5953]

def c12 : List ℕ :=
  [43, 293, 601, 929, 1277, 1609, 1997, 2357, 2729, 3137, 3533, 3917, 4297, 4729, 5147,
    5563, 5981]

def c13 : List ℕ :=
  [47, 307, 607, 937, 1279, 1613, 1999, 2371, 2731, 3163, 3539, 3919, 4327, 4733, 5153,
    5569, 5987]

def c14 : List ℕ :=
  [53, 311, 613, 941, 1283, 1619, 2003, 2377, 2741, 3167, 3541, 3923, 4337, 4751, 5167, 5573]

def c15 : List ℕ :=
  [59, 313, 617, 947, 1289, 1621, 2011, 2381, 2749, 3169, 3547, 3929, 4339, 4759, 5171, 5581]

def c16 : List ℕ :=
  [61, 317, 619, 953, 1291, 1627, 2017, 2383, 2753, 3181, 3557, 3931, 4349, 4783, 5179, 5591]

def c17 : List ℕ :=
  [67, 331, 631, 967, 1297, 1637, 2027, 2389, 2767, 3187, 3559, 3943, 4357, 4787, 5189, 5623]

def c18 : List ℕ :=
  [71, 337, 641, 971, 1301, 1657, 2029, 2393, 2777, 3191, 3571, 3947, 4363, 4789, 5197, 5639]

def c19 : List ℕ :=
  [73, 347, 643, 977, 1303, 1663, 2039, 2399, 2789, 3203, 3581, 3967, 4373, 4793, 5209, 5641]

def c20 : List ℕ :=
  [79, 349, 647, 983, 1307, 1667, 2053, 2411, 2791, 3209, 3583, 3989, 4391, 4799, 5227, 5647]

def c21 : List ℕ :=
  [83, 353, 653, 991, 1319, 1669, 2063, 2417, 2797, 3217, 3593, 4001, 4397, 4801, 5231, 5651]

def c22 : List ℕ :=
  [89, 359, 659, 997, 1321, 1693, 2069, 2423, 2801, 3221, 3607, 4003, 4409, 4813, 5233, 5653]

def c23 : List ℕ :=
  [97, 367, 661, 1009, 1327, 1697, 2081, 2437, 2803, 3229, 3613, 4007, 4421, 4817, 5237, 5657]

def c24 : List ℕ :=
  [101, 373, 673, 1013, 1361, 1699, 2083, 2441, 2819, 3251, 3617, 4013, 4423, 4831, 5261,
    5659]

def c25 : List ℕ :=
  [103, 379, 677, 1019, 1367, 1709, 2087, 2447, 2833, 3253, 3623, 4019, 4441, 4861, 5273,
    5669]

def c26 : List ℕ :=
  [107, 383, 683, 1021, 1373, 1721, 2089, 2459, 2837, 3257, 3631, 4021, 4447, 4871, 5279,
    5683]

def c27 : List ℕ :=
  [109, 389, 691, 1031, 1381, 1723, 2099, 2467, 2843, 3259, 3637, 4027, 4451, 4877, 5281,
    5689]

def c28 : List ℕ :=
  [113, 397, 701, 1033, 1399, 1733, 2111, 2473, 2851, 3271, 3643, 4049, 4457, 4889, 5297,
    5693]

def c29 : List ℕ :=
  [127, 401, 709, 1039, 1409, 1741, 2113, 2477, 2857, 3299, 3659, 4051, 4463, 4903, 5303,
    5701]

def c30 : List ℕ :=
  [131, 409, 719, 1049, 1423, 1747, 2129, 2503, 2861, 3301, 3671, 4057, 4481, 4909, 5309,
    5711]

def c31 : List ℕ :=
  [137, 419, 727, 1051, 1427, 1753, 2131, 2521, 2879, 3307, 3673, 4073, 4483, 4919, 5323,
    5717]

def c32 : List ℕ :=
  [139, 421, 733, 1061, 1429, 1759, 2137, 2531, 2887, 3313, 3677, 4079, 4493, 4931, 5333,
    5737]

def c33 : List ℕ :=
  [149, 431, 739, 1063, 1433, 1777, 2141, 2539, 2897, 3319, 3691, 4091, 4507, 4933, 5347,
    5741]

def c34 : List ℕ :=
  [151, 433, 743, 1069, 1439, 1783, 2143, 2543, 2903, 3323, 3697, 4093, 4513, 4937, 5351,
    5743]

def c35 : List ℕ :=
  [157, 439, 751, 1087, 1447, 1787, 2153, 2549, 2909, 3329, 3701, 4099, 4517, 4943, 5381,
    5749]

def c36 : List ℕ :=
  [163, 443, 757, 1091, 1451, 1789, 2161, 2551, 2917, 3331, 3709, 4111, 4519, 4951, 5387,
    5779]

def c37 : List ℕ :=
  [167, 449, 761, 1093, 1453, 1801, 2179, 2557, 2927, 3343, 3719, 4127, 4523, 4957, 5393,
    5783]

def c38 : List ℕ :=
  [173, 457, 769, 1097, 1459, 1811, 2203, 2579, 2939, 3347, 3727, 4129, 4547, 4967, 5399,
    5791]

def c39 : List ℕ :=
  [179, 461, 773, 1103, 1471, 1823, 2207, 2591, 2953, 3359, 3733, 4133, 4549, 4969, 5407,
    5801]

def c40 : List ℕ :=
  [181, 463, 787, 1109, 1481, 1831, 2213, 2593, 2957, 3361, 3739, 4139, 4561, 4973, 5413,
    5807]

def c41 : List ℕ :=
  [191, 467, 797, 1117, 1483, 1847, 2221, 2609, 2963, 3371, 3761, 4153, 4567, 4987, 5417,
    5813]

def c42 : List ℕ :=
  [193, 479, 809, 1123, 1487, 1861, 2237, 2617, 2969, 3373, 3767, 4157, 4583, 4993, 5419,
    5821]

def c43 : List ℕ :=
  [197, 487, 811, 1129, 1489, 1867, 2239, 2621, 2971, 3389, 3769, 4159, 4591, 4999, 5431,
    5827]

def c44 : List ℕ :=
  [199, 491, 821, 1151, 1493, 1871, 2243, 2633, 2999, 3391, 3779, 4177, 4597, 5003, 5437,
    5839]

def c45 : List ℕ :=
  [211, 499, 823, 1153, 1499, 1873, 2251, 2647, 3001, 3407, 3793, 4201, 4603, 5009, 5441,
    5843]

def c46 : List ℕ :=
  [223, 503, 827, 1163, 1511, 1877, 2267, 2657, 3011, 3413, 3797, 4211, 4621, 5011, 5443,
    5849]

def c47 : List ℕ :=
  [227, 509, 829, 1171, 1523, 1879, 2269, 2659, 3019, 3433, 3803, 4217, 4637, 5021, 5449,
    5851]

def L : List ℕ :=
  c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9 ++ c10 ++ c11 ++ c12 ++ c13 ++ c14 ++ c15 ++ c16 ++ c17 ++ c18 ++ c19 ++ c20 ++ c21 ++ c22 ++ c23 ++ c24 ++ c25 ++ c26 ++ c27 ++ c28 ++ c29 ++ c30 ++ c31 ++ c32 ++ c33 ++ c34 ++ c35 ++ c36 ++ c37 ++ c38 ++ c39 ++ c40 ++ c41 ++ c42 ++ c43 ++ c44 ++ c45 ++ c46 ++ c47

/-- The elimination order. -/
def ord : List ℕ :=
  [131, 157, 167, 173, 199, 223, 233, 241, 271, 293, 317, 353, 383, 389, 401, 409, 419, 421,
    443, 457, 467, 487, 491, 503, 509, 523, 541, 557, 563, 569, 599, 601, 607, 613, 619, 641,
    659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773,
    797, 821, 823, 827, 839, 857, 859, 863, 881, 883, 887, 907, 911, 929, 937, 977, 983, 997,
    1009, 1013, 1019, 1021, 1039, 1051, 1061, 1063, 1087, 1091, 1093, 1097, 1117, 1129, 1163,
    1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1283,
    1289, 1291, 1297, 1301, 1307, 1319, 1321, 1361, 1373, 1381, 1409, 1423, 1427, 1429, 1433,
    1447, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1523, 1531, 1549, 1553, 1559, 1579, 1583,
    1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697,
    1709, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1787, 1801, 1811, 1823, 1831, 1847, 1861,
    1871, 1877, 1879, 1889, 1901, 1907, 1931, 1933, 1949, 1951, 1973, 1993, 1997, 2003, 2011,
    2027, 2029, 2053, 2063, 2069, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2137, 2141, 2143,
    2153, 2161, 2179, 2203, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287,
    2293, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2399, 2411,
    2417, 2423, 2437, 2441, 2447, 2459, 2467, 2477, 2503, 2531, 2539, 2543, 2549, 2551, 2579,
    2591, 2593, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2677, 2683, 2687, 2689, 2693, 2707,
    2711, 2719, 2729, 2731, 2741, 2753, 2767, 2777, 2789, 2791, 2797, 2803, 2833, 2837, 2843,
    2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999,
    3011, 3023, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167,
    3169, 3181, 3187, 3191, 3209, 3217, 3221, 3251, 3257, 3259, 3271, 3299, 3301, 3307, 3319,
    3323, 3329, 3331, 3343, 3347, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457,
    3461, 3463, 3469, 3491, 3499, 3511, 3517, 3529, 3533, 3547, 3557, 3559, 3581, 3583, 3593,
    3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709,
    3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847,
    3851, 3853, 3863, 3881, 3889, 3907, 3911, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989,
    4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4079, 4091, 4093, 4099, 4111,
    4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241,
    4243, 4253, 4259, 4261, 4271, 4273, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373,
    4391, 4397, 4409, 4421, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517,
    4519, 4523, 4547, 4549, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651,
    4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4801,
    4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4919, 4931, 4937, 4943, 4951, 4957, 4967,
    4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081,
    5087, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233,
    5237, 5261, 5279, 5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351, 5387, 5393, 5399, 5407,
    5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5501, 5503, 5507, 5519,
    5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653,
    5657, 5669, 5683, 5689, 5693, 5701, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801,
    5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897,
    5903, 5923, 5927, 5939, 5953, 5981, 5987, 41, 53, 71, 73, 89, 97, 101, 127, 137, 151,
    179, 197, 227, 229, 251, 257, 269, 281, 283, 307, 311, 331, 337, 349, 367, 373, 433, 449,
    461, 463, 479, 521, 547, 571, 577, 587, 593, 617, 631, 643, 787, 811, 829, 853, 941, 947,
    953, 1031, 1033, 1103, 1123, 1151, 1279, 1303, 1327, 1367, 1399, 1451, 1453, 1459, 1543,
    1567, 1783, 1789, 1867, 1873, 1979, 1987, 1999, 2017, 2081, 2131, 2207, 2297, 2389, 2393,
    2473, 2521, 2557, 2671, 2699, 2713, 2749, 2851, 2857, 3001, 3019, 3037, 3203, 3229, 3253,
    3313, 3359, 3527, 3539, 3877, 3917, 4423, 4793, 4799, 4933, 5099, 5101, 5273, 5483, 17,
    19, 31, 43, 61, 67, 79, 83, 107, 109, 149, 163, 181, 191, 193, 211, 239, 263, 277, 313,
    347, 379, 397, 431, 439, 499, 647, 653, 809, 919, 967, 971, 991, 1049, 1069, 1109, 1153,
    1439, 1511, 1571, 1699, 1721, 1913, 2039, 2609, 2801, 2819, 3541, 3571, 4073, 4283, 4561,
    4657, 4909, 5381, 5659, 5711, 5, 7, 11, 13, 23, 29, 37, 47, 59, 103, 113, 139, 359, 877,
    3467, 3]

/-- Twice the product of `L`. -/
def M : ℕ :=
  2670335917515418309309542620582916215688138544543547803143234472484615591111452384474381982935795459405364713544976605793440486139693858795858911442210419419982604016578443917323878195182307977301394090582015895567129216661686267912525338441407384609559625982033458031008117911233001386583780418066513647011858161804136268753797578662798080070445749019129287928187084699163529781677226543197153498874476960016137230517278866050058132981579420277681213805623915907608438851747400228677147950878727513427558907779156924109046994140468944884935182153374141996133192560330938528033385224584321749549131213098393818461379345553172431992707573858420943926962802095660045406689363167867542279934100859614777430845859696604970446039239507972638564975985741182552595593993420581922402353757732016241000712262354600377942702487843917735544361797208295780291374140414734620706951033825121048352240170564682222446558115486229913520219954266619835231351966762350109205412356441978946861386786361061964106386093403414091766899638443725661309874540901267319140686967849928019134283312629423172194880971386620723874494536963933232901657436418356649879404339513978205613955613022542781083995741373926899523296382186222286776738035296205607544964735207870252138172769107719828391414813463204264772090213108091138540737463817731873096728239380951926645796218855633214490351656023359060351575458457518753334679620382779108279440658063749308467334460752221812650792709348446103041217538089092879264038252262819746985080448514776235116153748723144114482205627471406293168012490653121234773430473691734849036154636605184683663248615262207894462411000117594864666428161294738147321382849083059231166390134370975354307690471274266218994647448765271981679538612907470661830779859710469425535733720130817307193296408308093826999500999642106805944259892023457611218769822397574684072735210452135567900661047908968805737427332577774368779938803682869196513501317012389734678912602709841336783963548473294684397411618367046347681698244128756321502983733478336908702814056298677085509431341240119890890041205735731449061852302723417415671933486638289093731549287632525965844857195772531192758566070135981740353982571549214184512975962354732200071336161088395340396572473449055137297975660410605236253617709657956590368317115627384818771061899191106991184409982751617300947878306515581000843742571736320122235923601015315320487338117878021217953311408596816995035941682677720650257565262790622070659300315137748124296849747809060703710229845762052982502138110994742148947513226218873376913030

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

lemma all_app {f : ℕ → Bool} {a b : List ℕ} (ha : a.all f = true) (hb : b.all f = true) :
    (a ++ b).all f = true := by
  simp only [List.all_append, ha, hb, Bool.and_self]

theorem check_pairs : (L.all fun p => L.all fun r => pairOK p r) = true := by
  show (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9 ++ c10 ++ c11 ++ c12 ++ c13 ++ c14 ++ c15 ++ c16 ++ c17 ++ c18 ++ c19 ++ c20 ++ c21 ++ c22 ++ c23 ++ c24 ++ c25 ++ c26 ++ c27 ++ c28 ++ c29 ++ c30 ++ c31 ++ c32 ++ c33 ++ c34 ++ c35 ++ c36 ++ c37 ++ c38 ++ c39 ++ c40 ++ c41 ++ c42 ++ c43 ++ c44 ++ c45 ++ c46 ++ c47).all (fun p => L.all fun r => pairOK p r) = true
  exact (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app chk0 chk1) chk2) chk3) chk4) chk5) chk6) chk7) chk8) chk9) chk10) chk11) chk12) chk13) chk14) chk15) chk16) chk17) chk18) chk19) chk20) chk21) chk22) chk23) chk24) chk25) chk26) chk27) chk28) chk29) chk30) chk31) chk32) chk33) chk34) chk35) chk36) chk37) chk38) chk39) chk40) chk41) chk42) chk43) chk44) chk45) chk46) chk47)

theorem check_L : (L.all fun q => decide (q < 6400) && isQ q && M % q == 0) = true := by
  decide +kernel

theorem check_complete :
    ((List.range 6001).all fun p => !isQ p || decide (p < 3) || L.contains p) = true := by
  decide +kernel

lemma mem_L {p : ℕ} (hp : p.Prime) (h2 : 2 < p) (hX : p ≤ 6000) : p ∈ L := by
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
    ∃ q : ℕ, q.Prime ∧ q ∣ (p ^ r - 1) / (p - 1) ∧ (6000 < q ∨ ord.idxOf q < ord.idxOf p) := by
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

theorem finite_range : ∀ P : ℕ, 5000 < P → P ≤ 6000 → ∀ S : Finset ℕ, S.Nonempty →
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

end OMA.P_mse_3534503_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mse_3534503_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  fun P hP hPX => OMA.P_mse_3534503_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1.finite_range P hP hPX
