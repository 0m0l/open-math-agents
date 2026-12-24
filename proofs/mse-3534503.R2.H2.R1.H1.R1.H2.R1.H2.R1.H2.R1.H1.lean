import OMAReductions.R_mse_3534503_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Kernel-checked range 4001 to 5000 for the stuck prime set step

One elimination order of the odd primes up to 5000 works for every bound up to 5000. Each
geometric sum of odd prime length either has a prime factor above 5000, found by stripping
all factors shared with twice the product of the odd primes up to 5000, or has a prime factor
earlier in the order. The kernel checks every pair, in 32 chunks.
-/

namespace OMA.P_mse_3534503_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1

/-- Trial division up to `71`, exact below `5184`. -/
def isQ (q : ℕ) : Bool :=
  decide (2 ≤ q) && (List.range 72).all (fun d => decide (d < 2) || decide (q < d * d) || q % d != 0)

lemma isQ_iff {q : ℕ} (hq : q < 5184) : isQ q = true ↔ q.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [isQ, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm hms hdvd => ?_⟩
    have hmm : m * m ≤ q := Nat.le_sqrt.mp hms
    have hmB : m < 72 := by nlinarith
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

/-- The odd primes up to `5000`, in chunks. -/
def c0 : List ℕ :=
  [3, 139, 317, 521, 733, 953, 1181, 1429, 1627, 1889, 2137, 2383, 2663, 2887, 3181, 3449,
    3677, 3931, 4219, 4493, 4783]

def c1 : List ℕ :=
  [5, 149, 331, 523, 739, 967, 1187, 1433, 1637, 1901, 2141, 2389, 2671, 2897, 3187, 3457,
    3691, 3943, 4229, 4507, 4787]

def c2 : List ℕ :=
  [7, 151, 337, 541, 743, 971, 1193, 1439, 1657, 1907, 2143, 2393, 2677, 2903, 3191, 3461,
    3697, 3947, 4231, 4513, 4789]

def c3 : List ℕ :=
  [11, 157, 347, 547, 751, 977, 1201, 1447, 1663, 1913, 2153, 2399, 2683, 2909, 3203, 3463,
    3701, 3967, 4241, 4517, 4793]

def c4 : List ℕ :=
  [13, 163, 349, 557, 757, 983, 1213, 1451, 1667, 1931, 2161, 2411, 2687, 2917, 3209, 3467,
    3709, 3989, 4243, 4519, 4799]

def c5 : List ℕ :=
  [17, 167, 353, 563, 761, 991, 1217, 1453, 1669, 1933, 2179, 2417, 2689, 2927, 3217, 3469,
    3719, 4001, 4253, 4523, 4801]

def c6 : List ℕ :=
  [19, 173, 359, 569, 769, 997, 1223, 1459, 1693, 1949, 2203, 2423, 2693, 2939, 3221, 3491,
    3727, 4003, 4259, 4547, 4813]

def c7 : List ℕ :=
  [23, 179, 367, 571, 773, 1009, 1229, 1471, 1697, 1951, 2207, 2437, 2699, 2953, 3229, 3499,
    3733, 4007, 4261, 4549, 4817]

def c8 : List ℕ :=
  [29, 181, 373, 577, 787, 1013, 1231, 1481, 1699, 1973, 2213, 2441, 2707, 2957, 3251, 3511,
    3739, 4013, 4271, 4561, 4831]

def c9 : List ℕ :=
  [31, 191, 379, 587, 797, 1019, 1237, 1483, 1709, 1979, 2221, 2447, 2711, 2963, 3253, 3517,
    3761, 4019, 4273, 4567, 4861]

def c10 : List ℕ :=
  [37, 193, 383, 593, 809, 1021, 1249, 1487, 1721, 1987, 2237, 2459, 2713, 2969, 3257, 3527,
    3767, 4021, 4283, 4583, 4871]

def c11 : List ℕ :=
  [41, 197, 389, 599, 811, 1031, 1259, 1489, 1723, 1993, 2239, 2467, 2719, 2971, 3259, 3529,
    3769, 4027, 4289, 4591, 4877]

def c12 : List ℕ :=
  [43, 199, 397, 601, 821, 1033, 1277, 1493, 1733, 1997, 2243, 2473, 2729, 2999, 3271, 3533,
    3779, 4049, 4297, 4597, 4889]

def c13 : List ℕ :=
  [47, 211, 401, 607, 823, 1039, 1279, 1499, 1741, 1999, 2251, 2477, 2731, 3001, 3299, 3539,
    3793, 4051, 4327, 4603, 4903]

def c14 : List ℕ :=
  [53, 223, 409, 613, 827, 1049, 1283, 1511, 1747, 2003, 2267, 2503, 2741, 3011, 3301, 3541,
    3797, 4057, 4337, 4621, 4909]

def c15 : List ℕ :=
  [59, 227, 419, 617, 829, 1051, 1289, 1523, 1753, 2011, 2269, 2521, 2749, 3019, 3307, 3547,
    3803, 4073, 4339, 4637, 4919]

def c16 : List ℕ :=
  [61, 229, 421, 619, 839, 1061, 1291, 1531, 1759, 2017, 2273, 2531, 2753, 3023, 3313, 3557,
    3821, 4079, 4349, 4639, 4931]

def c17 : List ℕ :=
  [67, 233, 431, 631, 853, 1063, 1297, 1543, 1777, 2027, 2281, 2539, 2767, 3037, 3319, 3559,
    3823, 4091, 4357, 4643, 4933]

def c18 : List ℕ :=
  [71, 239, 433, 641, 857, 1069, 1301, 1549, 1783, 2029, 2287, 2543, 2777, 3041, 3323, 3571,
    3833, 4093, 4363, 4649, 4937]

def c19 : List ℕ :=
  [73, 241, 439, 643, 859, 1087, 1303, 1553, 1787, 2039, 2293, 2549, 2789, 3049, 3329, 3581,
    3847, 4099, 4373, 4651, 4943]

def c20 : List ℕ :=
  [79, 251, 443, 647, 863, 1091, 1307, 1559, 1789, 2053, 2297, 2551, 2791, 3061, 3331, 3583,
    3851, 4111, 4391, 4657, 4951]

def c21 : List ℕ :=
  [83, 257, 449, 653, 877, 1093, 1319, 1567, 1801, 2063, 2309, 2557, 2797, 3067, 3343, 3593,
    3853, 4127, 4397, 4663, 4957]

def c22 : List ℕ :=
  [89, 263, 457, 659, 881, 1097, 1321, 1571, 1811, 2069, 2311, 2579, 2801, 3079, 3347, 3607,
    3863, 4129, 4409, 4673, 4967]

def c23 : List ℕ :=
  [97, 269, 461, 661, 883, 1103, 1327, 1579, 1823, 2081, 2333, 2591, 2803, 3083, 3359, 3613,
    3877, 4133, 4421, 4679, 4969]

def c24 : List ℕ :=
  [101, 271, 463, 673, 887, 1109, 1361, 1583, 1831, 2083, 2339, 2593, 2819, 3089, 3361,
    3617, 3881, 4139, 4423, 4691, 4973]

def c25 : List ℕ :=
  [103, 277, 467, 677, 907, 1117, 1367, 1597, 1847, 2087, 2341, 2609, 2833, 3109, 3371,
    3623, 3889, 4153, 4441, 4703, 4987]

def c26 : List ℕ :=
  [107, 281, 479, 683, 911, 1123, 1373, 1601, 1861, 2089, 2347, 2617, 2837, 3119, 3373,
    3631, 3907, 4157, 4447, 4721, 4993]

def c27 : List ℕ :=
  [109, 283, 487, 691, 919, 1129, 1381, 1607, 1867, 2099, 2351, 2621, 2843, 3121, 3389,
    3637, 3911, 4159, 4451, 4723, 4999]

def c28 : List ℕ :=
  [113, 293, 491, 701, 929, 1151, 1399, 1609, 1871, 2111, 2357, 2633, 2851, 3137, 3391,
    3643, 3917, 4177, 4457, 4729]

def c29 : List ℕ :=
  [127, 307, 499, 709, 937, 1153, 1409, 1613, 1873, 2113, 2371, 2647, 2857, 3163, 3407,
    3659, 3919, 4201, 4463, 4733]

def c30 : List ℕ :=
  [131, 311, 503, 719, 941, 1163, 1423, 1619, 1877, 2129, 2377, 2657, 2861, 3167, 3413,
    3671, 3923, 4211, 4481, 4751]

def c31 : List ℕ :=
  [137, 313, 509, 727, 947, 1171, 1427, 1621, 1879, 2131, 2381, 2659, 2879, 3169, 3433,
    3673, 3929, 4217, 4483, 4759]

def L : List ℕ :=
  c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9 ++ c10 ++ c11 ++ c12 ++ c13 ++ c14 ++ c15 ++ c16 ++ c17 ++ c18 ++ c19 ++ c20 ++ c21 ++ c22 ++ c23 ++ c24 ++ c25 ++ c26 ++ c27 ++ c28 ++ c29 ++ c30 ++ c31

/-- The elimination order. -/
def ord : List ℕ :=
  [127, 131, 157, 167, 173, 199, 223, 233, 241, 271, 293, 311, 317, 331, 353, 383, 389, 401,
    409, 419, 421, 443, 457, 467, 479, 487, 491, 503, 509, 523, 541, 557, 563, 569, 577, 599,
    601, 607, 613, 619, 641, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743,
    751, 757, 761, 769, 773, 797, 821, 823, 827, 839, 853, 857, 859, 863, 881, 883, 887, 907,
    911, 929, 937, 953, 977, 983, 997, 1009, 1013, 1019, 1021, 1039, 1051, 1061, 1063, 1087,
    1091, 1093, 1097, 1117, 1123, 1129, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223,
    1229, 1231, 1237, 1249, 1259, 1277, 1283, 1289, 1291, 1297, 1301, 1307, 1319, 1321, 1361,
    1367, 1373, 1381, 1409, 1423, 1427, 1429, 1433, 1447, 1471, 1481, 1483, 1487, 1489, 1493,
    1499, 1523, 1531, 1543, 1549, 1553, 1559, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619,
    1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1709, 1723, 1733, 1741, 1747, 1753,
    1759, 1777, 1787, 1801, 1811, 1823, 1831, 1847, 1861, 1871, 1877, 1879, 1889, 1901, 1907,
    1931, 1933, 1949, 1951, 1973, 1993, 1997, 2003, 2011, 2017, 2027, 2029, 2053, 2063, 2069,
    2083, 2087, 2089, 2099, 2111, 2113, 2129, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2213,
    2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2309, 2311, 2333, 2339,
    2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2393, 2399, 2411, 2417, 2423, 2437, 2441,
    2447, 2459, 2467, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2579, 2591, 2593, 2617,
    2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2707, 2711, 2719,
    2729, 2731, 2741, 2753, 2767, 2777, 2789, 2791, 2797, 2803, 2833, 2837, 2843, 2851, 2861,
    2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3011,
    3023, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169,
    3181, 3187, 3191, 3209, 3217, 3221, 3251, 3257, 3259, 3271, 3299, 3301, 3307, 3319, 3323,
    3329, 3331, 3343, 3347, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461,
    3463, 3469, 3491, 3499, 3511, 3517, 3529, 3533, 3547, 3557, 3559, 3581, 3583, 3593, 3607,
    3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719,
    3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851,
    3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967,
    3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4079, 4091, 4093, 4099,
    4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231,
    4241, 4243, 4253, 4259, 4261, 4271, 4273, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363,
    4373, 4391, 4397, 4409, 4421, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513,
    4517, 4519, 4523, 4547, 4549, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649,
    4651, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789,
    4793, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4919, 4931, 4933, 4937, 4943,
    4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 19, 31, 41, 53, 67, 71, 73, 83, 89, 97,
    101, 107, 137, 149, 151, 163, 179, 191, 197, 211, 227, 229, 239, 251, 257, 269, 277, 281,
    283, 307, 337, 349, 367, 373, 397, 431, 433, 439, 449, 461, 463, 521, 547, 571, 587, 593,
    617, 631, 643, 647, 653, 787, 809, 811, 829, 919, 941, 947, 967, 971, 991, 1031, 1033,
    1049, 1069, 1103, 1109, 1151, 1279, 1303, 1327, 1399, 1451, 1453, 1459, 1511, 1567, 1571,
    1699, 1721, 1783, 1789, 1867, 1873, 1913, 1979, 1987, 1999, 2039, 2081, 2131, 2207, 2297,
    2389, 2473, 2557, 2609, 2699, 2713, 2749, 2801, 2819, 2857, 3001, 3019, 3037, 3203, 3229,
    3253, 3313, 3359, 3527, 3539, 3541, 4073, 4283, 4423, 4561, 4657, 4799, 4909, 5, 7, 11,
    17, 23, 29, 37, 43, 47, 59, 61, 79, 109, 113, 181, 193, 263, 313, 347, 359, 379, 499,
    877, 1153, 1439, 3467, 3571, 13, 103, 139, 3]

/-- Twice the product of `L`. -/
def M : ℕ :=
  1324915058464619246850195224101627242766135855202412634436161506798734598211081334834438369439970398752635069467023974179719886835221476394522632593069800702147763029249851810352184069523809925837859960000873463392616722147063806280237580604765880362152213990742240798921969747411835871544987928159053473305200268882069035869086612577229901912967631127091884053659169250005864882105202343786219182420828702373239266179201085701637921227833859270041063845420350978489975143434499412847079683387555802518174848774993194750733511518164050488256227627820320536139242782554836517551784827113517505195764519930197086173303390919198146214249272391439398797919560227945818820717769824681678787653215636777885516826811860695709268881675201327434778818488019329953882776981185427763788317295594004701625414156976811811703248545869418344108623474431671739177864868425214451184784177942109210656415224836248504244653411973340882370247311353159349670041041936798397734311656777263421114122708900261461230284164433370664650688263800602161125625189825310217531488712026629582544074515123393501709860053593047897973779321865683567737105814946175662262785747201053241781081313782719770741949525605261599831410033505629679183978958973166582228642378262769205732115098694828140347177202530839904503303157741069957636309956774910111645503251284847841980581653957723184760175455057330960020140196152739147796979315576896606224749390940895966241347760554404520659712606379635704031286337387094227119414006617180792015407884443748551594483929146906829812413760519059432841200436951302843139640707284347726654198219513898555458278404292159720021679563680886604117647837104463689704625135218070821694700391231810509111546416165563909363266594126525305177011160288371286655726078381041035606582769438210010401869577898627589288891797295074242688284847668818587278841298938329878109002428144901349985365263344762978153017521598032719318380225277388943506120948835248477449968577273396453249359568903986130568875507640775890859854476964976211399133204805592364477627954665375800020679180632222472379653633557120873804559984527098207303427251770519881424112004030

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

lemma all_app {f : ℕ → Bool} {a b : List ℕ} (ha : a.all f = true) (hb : b.all f = true) :
    (a ++ b).all f = true := by
  simp only [List.all_append, ha, hb, Bool.and_self]

theorem check_pairs : (L.all fun p => L.all fun r => pairOK p r) = true := by
  show (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9 ++ c10 ++ c11 ++ c12 ++ c13 ++ c14 ++ c15 ++ c16 ++ c17 ++ c18 ++ c19 ++ c20 ++ c21 ++ c22 ++ c23 ++ c24 ++ c25 ++ c26 ++ c27 ++ c28 ++ c29 ++ c30 ++ c31).all (fun p => L.all fun r => pairOK p r) = true
  exact (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app chk0 chk1) chk2) chk3) chk4) chk5) chk6) chk7) chk8) chk9) chk10) chk11) chk12) chk13) chk14) chk15) chk16) chk17) chk18) chk19) chk20) chk21) chk22) chk23) chk24) chk25) chk26) chk27) chk28) chk29) chk30) chk31)

theorem check_L : (L.all fun q => decide (q < 5184) && isQ q && M % q == 0) = true := by
  decide +kernel

theorem check_complete :
    ((List.range 5001).all fun p => !isQ p || decide (p < 3) || L.contains p) = true := by
  decide +kernel

lemma mem_L {p : ℕ} (hp : p.Prime) (h2 : 2 < p) (hX : p ≤ 5000) : p ∈ L := by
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
    ∃ q : ℕ, q.Prime ∧ q ∣ (p ^ r - 1) / (p - 1) ∧ (5000 < q ∨ ord.idxOf q < ord.idxOf p) := by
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

theorem finite_range : ∀ P : ℕ, 4000 < P → P ≤ 5000 → ∀ S : Finset ℕ, S.Nonempty →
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

end OMA.P_mse_3534503_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mse_3534503_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 :=
  fun P hP hPX => OMA.P_mse_3534503_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1.finite_range P hP hPX
