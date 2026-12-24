import OMAReductions.R_oeis_a006881_R2_H1_R1
import Mathlib

-- Credit: @mjkang-estrella
/-
Adapted from my proof for oeis-a000954.R1.H2.R2.H1.
The conclusion below keeps the lower bound on the small prime.

This is an odd-only interval sieve. Number the odd candidates starting
with 3. A quotient of two binary repunits gives a bit at every multiple
of p, and shifting it aligns that pattern to the current interval.
Marking such multiples for each odd prime up to 10,000 leaves only
primes among the candidates in range. In the initial interval this can
also mark a prime itself, so restore the small primes from the table.

To check all the requested sums in parallel, shift the surviving bits
by the index of each allowed small prime. The union must contain the
entire target interval. A margin on its left allows the second summand
to lie in the preceding interval. The finite tables, the shifts and
the final bit equalities are all checked by the kernel.
-/

namespace OddPairs

def big : List ℕ := [
  3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
  79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179,
  181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283,
  293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419,
  421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547,
  557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661,
  673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811,
  821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947,
  953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087,
  1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229,
  1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381,
  1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523,
  1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663,
  1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823,
  1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993,
  1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131,
  2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293,
  2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437,
  2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621,
  2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749,
  2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909,
  2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083,
  3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259,
  3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433,
  3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581,
  3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733,
  3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911,
  3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073,
  4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241,
  4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421,
  4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591,
  4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759,
  4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943,
  4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099,
  5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281,
  5297, 5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449,
  5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641,
  5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801,
  5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953,
  5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143,
  6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311,
  6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481,
  6491, 6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679,
  6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841,
  6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001,
  7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211,
  7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417,
  7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561, 7573,
  7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727,
  7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927,
  7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117,
  8123, 8147, 8161, 8167, 8171, 8179, 8191, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291, 8293,
  8297, 8311, 8317, 8329, 8353, 8363, 8369, 8377, 8387, 8389, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8513,
  8521, 8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8599, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681,
  8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8761, 8779, 8783, 8803, 8807, 8819, 8821, 8831, 8837,
  8839, 8849, 8861, 8863, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9013,
  9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9199, 9203,
  9209, 9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391,
  9397, 9403, 9413, 9419, 9421, 9431, 9433, 9437, 9439, 9461, 9463, 9467, 9473, 9479, 9491, 9497, 9511, 9521, 9533, 9539,
  9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9661, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739,
  9743, 9749, 9767, 9769, 9781, 9787, 9791, 9803, 9811, 9817, 9829, 9833, 9839, 9851, 9857, 9859, 9871, 9883, 9887, 9901,
  9907, 9923, 9929, 9931, 9941, 9949, 9967, 9973]
def little : List ℕ := [
  3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
  79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179,
  181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283,
  293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419,
  421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547,
  557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661,
  673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811,
  821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947,
  953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087,
  1091, 1093]
def initial : ℕ := 0x240221901205041904a0910520c02520c00886020906520810000512084090496006c321240900268144021a0080c120941220a40a4024100110982034c001904229000240160864305005008929049128a24048340860221005848820001205065000308908008240b40a4012c30804114810012422c821204009808001060a44120169020824800a00068205205148a00940205064a0c32892110ca0190080900800806030830810002522134090804400c824004208141120a4494c300025101064808b4010c301800a0426184832020104402990d008800108a0180120022124c84892430426484022916002104430882184902522014012000810500480c329941224845000268024229021b4c04000422920014c160164009a41a4492000502102480c82002d008221140900049304a0110406194902c244b04240824200040a0cb4004402980410484996020124404830016902180494806082402122184000890c32186190800806812c041304809801325820040141965008a0434086012810c80124422902c101244a4086106132c24110036880802406030c141949300041b0022890520d00080c200941208a0510c001928104224844029128101a60840a2184d12d24584082880c100265108040029104a04904a69025320060a48b0116022500100886980c10d82420430916912006030092086d204044108348049221821a0034802132ca05144a4110412d841344b4084022480004c169960108264a0892110c009224b4026184c328244940928845005a05a04361821028a45244221128325841a4c90992120182514416894c308a25244b0902d021a6490cb4106c325261940b6894d325a65b7

def stride : ℕ := 125000
def width : ℕ := 125546
def full (k : ℕ) := Nat.sub (Nat.shiftLeft 1 k) 1
def pat (p : ℕ) :=
  Nat.div (full (Nat.mul p (Nat.add (Nat.div width p) 2))) (full p)
def offset (s p : ℕ) :=
  Nat.mod (Nat.add s (Nat.div (Nat.add p 3) 2)) p
def stripe (s p : ℕ) := Nat.shiftRight (pat p) (offset s p)

def eliminated (s : ℕ) := big.foldr (fun p m => Nat.lor (stripe s p) m) 0
def available (s : ℕ) := Nat.lor (cond (Nat.beq s 0) initial 0)
  (Nat.xor (eliminated s) (full width))
def spread (mask : ℕ) :=
  little.foldr (fun p m => Nat.lor (Nat.shiftLeft mask (Nat.div (Nat.sub p 3) 2)) m) 0
def check (a : ℕ) :=
  let s := Nat.sub a 546
  let u := Nat.shiftRight (spread (available s)) (Nat.sub a s)
  Nat.beq (Nat.land u (full stride)) (full stride)

lemma full_eq (k : ℕ) : full k = 2 ^ k - 1 := by
  change (1 : ℕ) <<< k - 1 = _
  rw [Nat.shiftLeft_eq,one_mul]

lemma full_bit (k i : ℕ) : (full k).testBit i = decide (i < k) := by
  rw [full_eq,Nat.testBit_two_pow_sub_one]

def geometric (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 1 + 2^p * geometric p n

lemma geometric_eq (p n : ℕ) :
    (2^p-1) * geometric p n + 1 = 2^(p*n) := by
  induction n with
  | zero => simp [geometric]
  | succ n ih =>
    rw [geometric,Nat.mul_succ,pow_add,← ih]
    have h : 2^p-1+1 = (2:ℕ)^p := Nat.sub_add_cancel (Nat.two_pow_pos _)
    calc
      _ = (2^p-1) + 1 + ((2^p-1)*geometric p n)*2^p := by ring
      _ = _ := by rw [h];ring

lemma geometric_bit (p n i : ℕ) (hp : 0 < p) (hi : i < p*n) (hd : p ∣ i) :
    (geometric p n).testBit i = true := by
  have hp' : 1 < (2:ℕ)^p := one_lt_pow₀ (by decide) hp.ne'
  induction n generalizing i with
  | zero => simp at hi
  | succ n ih =>
    rw [geometric]
    by_cases e : i=0
    · subst i
      rw [Nat.testBit_zero]
      have z : 2 ∣ (2:ℕ)^p := dvd_pow_self 2 hp.ne'
      simp [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left z (geometric p n))]
    have pi := Nat.le_of_dvd (Nat.pos_of_ne_zero e) hd
    rw [Nat.mul_succ] at hi
    have h := ih (i-p) (by omega) (Nat.dvd_sub hd (dvd_refl _))
    rw [Nat.testBit_eq_decide_div_mod_eq] at h ⊢
    have eq : (2:ℕ)^i = 2^p * 2^(i-p) := by rw [← pow_add,Nat.add_sub_of_le pi]
    rw [eq,← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt hp',zero_add]
    exact h

lemma pat_bit {p i : ℕ} (hp : 0 < p) (hi : i < width+p) (hd : p ∣ i) :
    (pat p).testBit i = true := by
  let n := width/p + 2
  have h : i < p*n := by
    unfold n
    rw [mul_add]
    have := Nat.mod_lt width hp
    have := Nat.mod_add_div width p
    omega
  have hp' : 1 < (2:ℕ)^p := one_lt_pow₀ (by decide) hp.ne'
  change ((full (p*n)) / full p).testBit i = _
  rw [full_eq,full_eq,← geometric_eq,Nat.add_sub_cancel,
    Nat.mul_div_cancel_left _ (by omega)]
  exact geometric_bit p n i hp h hd

lemma stripe_bit {p s i : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hi : i < width)
    (hd : p ∣ 2*(s+i)+3) : (stripe s p).testBit i = true := by
  have hodd := hp.odd_of_ne_two hp2
  have h : p ∣ s + (p+3)/2 + i := by
    apply (Nat.coprime_two_right.mpr hodd).dvd_of_dvd_mul_left
    have eq : 2*(s+(p+3)/2+i) = (2*(s+i)+3) + p := by
      obtain ⟨k,hk⟩ := hodd
      omega
    rw [eq]
    exact dvd_add hd (dvd_refl _)
  change (pat p >>> ((s+(p+3)/2)%p)).testBit i = _
  rw [Nat.testBit_shiftRight]
  apply pat_bit hp.pos (by have := Nat.mod_lt (s+(p+3)/2) hp.pos;omega)
  exact (((Nat.mod_modEq _ p).add_right i).dvd_iff (dvd_refl _)).mpr h

lemma union_bits (f : ℕ → ℕ) (l : List ℕ) (i : ℕ) :
    (l.foldr (fun p m => Nat.lor (f p) m) 0).testBit i = true ↔
      ∃ p ∈ l, (f p).testBit i = true := by
  induction l with
  | nil => simp
  | cons a l ih =>
    change (f a ||| (l.foldr (fun p m => Nat.lor (f p) m) 0)).testBit i = true ↔ _
    rw [Nat.testBit_or,Bool.or_eq_true,ih,List.exists_mem_cons_iff]


/- The lookup table for odd candidates 3 through 9999. -/
def trial (n : ℕ) :=
  (List.range 99).all fun j =>
    Nat.ble n (j+2) || !(Nat.beq (Nat.mod n (j+2)) 0)

lemma trial_correct {n : ℕ} (hn : 3 ≤ n) (hu : n ≤ 10000) :
    trial n = true ↔ n.Prime := by
  constructor
  · intro h
    by_contra he
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hp' : 2 ≤ p := hp.two_le
    have sq : p^2 ≤ n := Nat.minFac_sq_le_self (by omega) he
    have lb : p < n := by nlinarith
    have ub : p ≤ 100 := by nlinarith
    have e : (Nat.ble n (p-2+2) || !(Nat.beq ((n)%(p-2+2)) 0)) = true :=
      List.all_eq_true.mp h (p-2) (List.mem_range.mpr (by omega))
    rw [Nat.sub_add_cancel hp',Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n),
      Bool.or_eq_true,Nat.ble_eq] at e
    simp [lb.not_ge] at e
  intro hp
  refine List.all_eq_true.mpr ?_
  intro i _
  rw [Bool.or_eq_true]
  rcases le_or_gt n (i+2) with hi|hi
  · exact Or.inl (Nat.ble_eq.mpr hi)
  right
  change (!(Nat.beq (n%(i+2)) 0)) = true
  rw [Bool.not_eq_true']
  exact Bool.eq_false_iff.mpr fun h =>
    have z := (Nat.prime_def_lt.mp hp).2 (i+2) hi (Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h))
    by omega

def Listed (lo hi : ℕ) : Prop :=
  ∀ i, lo ≤ i → i < hi → initial.testBit i = trial (2*i+3)

lemma bundle {a b c : ℕ} (u : Listed a b) (v : Listed b c) : Listed a c := by
  intro i h1 h2
  rcases lt_or_ge i b with e|e
  · exact u i h1 e
  exact v i e h2

lemma table (a : ℕ) (h : ((List.range 125).all (fun j =>
    initial.testBit (a+j) == trial (2*(a+j)+3))) = true) : Listed a (a+125) := by
  intro i lo hi
  have e := eq_of_beq (List.all_eq_true.mp h (i-a) (List.mem_range.mpr (by omega)))
  rwa [Nat.add_sub_of_le lo] at e

set_option maxHeartbeats 8000000 in
lemma rows0 : Listed 0 625 :=
  (bundle (bundle (table 0 (by decide +kernel)) (table 125 (by decide +kernel))) (bundle (table 250 (by decide +kernel)) (bundle (table 375 (by decide +kernel)) (table 500 (by decide +kernel)))))

set_option maxHeartbeats 8000000 in
lemma rows5 : Listed 625 1250 :=
  (bundle (bundle (table 625 (by decide +kernel)) (table 750 (by decide +kernel))) (bundle (table 875 (by decide +kernel)) (bundle (table 1000 (by decide +kernel)) (table 1125 (by decide +kernel)))))

set_option maxHeartbeats 8000000 in
lemma rows10 : Listed 1250 1875 :=
  (bundle (bundle (table 1250 (by decide +kernel)) (table 1375 (by decide +kernel))) (bundle (table 1500 (by decide +kernel)) (bundle (table 1625 (by decide +kernel)) (table 1750 (by decide +kernel)))))

set_option maxHeartbeats 8000000 in
lemma rows15 : Listed 1875 2500 :=
  (bundle (bundle (table 1875 (by decide +kernel)) (table 2000 (by decide +kernel))) (bundle (table 2125 (by decide +kernel)) (bundle (table 2250 (by decide +kernel)) (table 2375 (by decide +kernel)))))

set_option maxHeartbeats 8000000 in
lemma rows20 : Listed 2500 3125 :=
  (bundle (bundle (table 2500 (by decide +kernel)) (table 2625 (by decide +kernel))) (bundle (table 2750 (by decide +kernel)) (bundle (table 2875 (by decide +kernel)) (table 3000 (by decide +kernel)))))

set_option maxHeartbeats 8000000 in
lemma rows25 : Listed 3125 3750 :=
  (bundle (bundle (table 3125 (by decide +kernel)) (table 3250 (by decide +kernel))) (bundle (table 3375 (by decide +kernel)) (bundle (table 3500 (by decide +kernel)) (table 3625 (by decide +kernel)))))

set_option maxHeartbeats 8000000 in
lemma rows30 : Listed 3750 4375 :=
  (bundle (bundle (table 3750 (by decide +kernel)) (table 3875 (by decide +kernel))) (bundle (table 4000 (by decide +kernel)) (bundle (table 4125 (by decide +kernel)) (table 4250 (by decide +kernel)))))

set_option maxHeartbeats 8000000 in
lemma rows35 : Listed 4375 5000 :=
  (bundle (bundle (table 4375 (by decide +kernel)) (table 4500 (by decide +kernel))) (bundle (table 4625 (by decide +kernel)) (bundle (table 4750 (by decide +kernel)) (table 4875 (by decide +kernel)))))

lemma rows : Listed 0 5000 :=
  (bundle (bundle (bundle (bundle (bundle (bundle (bundle rows0 rows5) rows10) rows15) rows20) rows25) rows30) rows35)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma big_ok : big = ((List.range 4999).filter initial.testBit).map (fun i => 2*i+3) := by
  apply eq_of_beq
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma little_ok : little.all (fun p =>
    decide (3 ≤ p ∧ p ≤ 1093) && trial p) = true := by decide +kernel


lemma first_primes {i : ℕ} (h : initial.testBit i = true) : Nat.Prime (2*i+3) := by
  have hi : i < 4999 := by
    by_contra! hn
    have he : initial < 2^i :=
      lt_of_lt_of_le (show initial < 2^4999 by decide +kernel) (Nat.pow_le_pow_right (by decide) hn)
    simp [Nat.testBit_lt_two_pow he] at h
  rw [rows i (by omega) (by omega)] at h
  exact (trial_correct (by omega) (by omega)).mp h

lemma big_list {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hu : p ≤ 10000) :
    p ∈ big := by
  have := hp.two_le
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two hp2
  let i := k-1
  have he : 2*i+3=p := by unfold i;omega
  rw [big_ok,List.mem_map]
  refine ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),?_⟩,he⟩
  rw [rows _ (by omega) (by omega),he]
  exact (trial_correct (by omega) hu).mpr hp

lemma little_list {p : ℕ} (hp : p ∈ little) :
    3 ≤ p ∧ p ≤ 1093 ∧ p.Prime := by
  have h := List.all_eq_true.mp little_ok p hp
  rw [Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2,(trial_correct h.1.1 (by omega)).mp h.2⟩

lemma survives {s i : ℕ} (hi : i < width) (hu : 2*(s+i)+3 ≤ 100000000)
    (h : (available s).testBit i = true) : Nat.Prime (2*(s+i)+3) := by
  change ((cond (Nat.beq s 0) initial 0) ||| ((eliminated s) ^^^ full width)).testBit i = true at h
  rw [Nat.testBit_or,Bool.or_eq_true] at h
  rcases h with h|h
  · by_cases hs : s=0
    · subst s
      simpa using (first_primes (i:=i) (by simpa using h))
    have e : Nat.beq s 0 = false := Bool.eq_false_iff.mpr fun h => hs (Nat.beq_eq.mp h)
    simp [e] at h
  by_contra he
  let n := 2*(s+i)+3
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by unfold n;omega)
  have sq : p^2 ≤ n := Nat.minFac_sq_le_self (by unfold n;omega) he
  have bd : p ≤ 10000 := by
    change n ≤ 100000000 at hu
    nlinarith
  have hd : p ∣ 2*(s+i)+3 := Nat.minFac_dvd n
  have odd : p ≠ 2 := by
    intro e
    rw [e] at hd
    omega
  have hb : (eliminated s).testBit i = true :=
    (union_bits (stripe s) big i).mpr ⟨p,big_list hp odd bd,stripe_bit hp odd hi hd⟩
  rw [Nat.testBit_xor,hb,full_bit,decide_eq_true hi] at h
  contradiction

def Pair (t : ℕ) := ∃ p : ℕ, 3 ≤ p ∧ p ≤ 1093 ∧ p.Prime ∧ (2*t+6-p).Prime

lemma spread_bit {s j : ℕ} (hj : j < width) (hu : 2*(s+j)+6 ≤ 100000000)
    (h : (spread (available s)).testBit j = true) : Pair (s+j) := by
  obtain ⟨p,hm,he⟩ := (union_bits (fun p => available s <<< ((p-3)/2)) little j).mp h
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨h3,hb,hp⟩ := little_list hm
  have hs := survives (s:=s) (i:=j-(p-3)/2) (by omega) (by omega) he.2
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
  refine ⟨p,h3,hb,hp,?_⟩
  rwa [show 2*(s+j)+6-p = 2*(s+(j-(p-3)/2))+3 by omega]

def Good (a b : ℕ) := ∀ t, a ≤ t → t < b → 2*t+6 ≤ 100000000 → Pair t

lemma certificate (a : ℕ) (h : check a = true) : Good a (a+stride) := by
  intro t ht hlt hu
  let s := a-546
  have bits : (spread (available s) >>> (a-s)) &&& full stride = full stride :=
    Nat.beq_eq.mp h
  have hat : t-a < stride := by omega
  have he := congrArg (fun u => Nat.testBit u (t-a)) bits
  change (((spread (available s) >>> (a-s)) &&& full stride).testBit (t-a)) = (full stride).testBit (t-a) at he
  rw [Nat.testBit_and,full_bit,decide_eq_true hat,Bool.and_true,Nat.testBit_shiftRight] at he
  have e : s+(a-s+(t-a))=t := by unfold s;omega
  have g : a-s+(t-a) < width := by
    have : width = stride+546 := rfl
    unfold s
    omega
  have v := spread_bit g (by rw [e];exact hu) he
  exact e ▸ v

lemma join {a b c : ℕ} (l : Good a b) (r : Good b c) : Good a c := by
  intro t ha hb ht
  rcases lt_or_ge t b with h|h
  · exact l t ha h ht
  exact r t h hb ht

set_option maxRecDepth 16000 in
set_option maxHeartbeats 18000000 in
lemma span0 : Good 0 2500000 :=
  (join (join (join (join (certificate 0 (by decide +kernel)) (certificate 125000 (by decide +kernel)))
    (join (certificate 250000 (by decide +kernel))
    (join (certificate 375000 (by decide +kernel)) (certificate 500000 (by decide +kernel)))))
    (join (join (certificate 625000 (by decide +kernel)) (certificate 750000 (by decide +kernel)))
    (join (certificate 875000 (by decide +kernel))
    (join (certificate 1000000 (by decide +kernel)) (certificate 1125000 (by decide +kernel))))))
    (join (join (join (certificate 1250000 (by decide +kernel)) (certificate 1375000 (by decide +kernel)))
    (join (certificate 1500000 (by decide +kernel))
    (join (certificate 1625000 (by decide +kernel)) (certificate 1750000 (by decide +kernel)))))
    (join (join (certificate 1875000 (by decide +kernel)) (certificate 2000000 (by decide +kernel)))
    (join (certificate 2125000 (by decide +kernel))
    (join (certificate 2250000 (by decide +kernel)) (certificate 2375000 (by decide +kernel)))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 18000000 in
lemma span20 : Good 2500000 5000000 :=
  (join (join (join (join (certificate 2500000 (by decide +kernel)) (certificate 2625000 (by decide +kernel)))
    (join (certificate 2750000 (by decide +kernel))
    (join (certificate 2875000 (by decide +kernel)) (certificate 3000000 (by decide +kernel)))))
    (join (join (certificate 3125000 (by decide +kernel)) (certificate 3250000 (by decide +kernel)))
    (join (certificate 3375000 (by decide +kernel))
    (join (certificate 3500000 (by decide +kernel)) (certificate 3625000 (by decide +kernel))))))
    (join (join (join (certificate 3750000 (by decide +kernel)) (certificate 3875000 (by decide +kernel)))
    (join (certificate 4000000 (by decide +kernel))
    (join (certificate 4125000 (by decide +kernel)) (certificate 4250000 (by decide +kernel)))))
    (join (join (certificate 4375000 (by decide +kernel)) (certificate 4500000 (by decide +kernel)))
    (join (certificate 4625000 (by decide +kernel))
    (join (certificate 4750000 (by decide +kernel)) (certificate 4875000 (by decide +kernel)))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 18000000 in
lemma span40 : Good 5000000 7500000 :=
  (join (join (join (join (certificate 5000000 (by decide +kernel)) (certificate 5125000 (by decide +kernel)))
    (join (certificate 5250000 (by decide +kernel))
    (join (certificate 5375000 (by decide +kernel)) (certificate 5500000 (by decide +kernel)))))
    (join (join (certificate 5625000 (by decide +kernel)) (certificate 5750000 (by decide +kernel)))
    (join (certificate 5875000 (by decide +kernel))
    (join (certificate 6000000 (by decide +kernel)) (certificate 6125000 (by decide +kernel))))))
    (join (join (join (certificate 6250000 (by decide +kernel)) (certificate 6375000 (by decide +kernel)))
    (join (certificate 6500000 (by decide +kernel))
    (join (certificate 6625000 (by decide +kernel)) (certificate 6750000 (by decide +kernel)))))
    (join (join (certificate 6875000 (by decide +kernel)) (certificate 7000000 (by decide +kernel)))
    (join (certificate 7125000 (by decide +kernel))
    (join (certificate 7250000 (by decide +kernel)) (certificate 7375000 (by decide +kernel)))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 18000000 in
lemma span60 : Good 7500000 10000000 :=
  (join (join (join (join (certificate 7500000 (by decide +kernel)) (certificate 7625000 (by decide +kernel)))
    (join (certificate 7750000 (by decide +kernel))
    (join (certificate 7875000 (by decide +kernel)) (certificate 8000000 (by decide +kernel)))))
    (join (join (certificate 8125000 (by decide +kernel)) (certificate 8250000 (by decide +kernel)))
    (join (certificate 8375000 (by decide +kernel))
    (join (certificate 8500000 (by decide +kernel)) (certificate 8625000 (by decide +kernel))))))
    (join (join (join (certificate 8750000 (by decide +kernel)) (certificate 8875000 (by decide +kernel)))
    (join (certificate 9000000 (by decide +kernel))
    (join (certificate 9125000 (by decide +kernel)) (certificate 9250000 (by decide +kernel)))))
    (join (join (certificate 9375000 (by decide +kernel)) (certificate 9500000 (by decide +kernel)))
    (join (certificate 9625000 (by decide +kernel))
    (join (certificate 9750000 (by decide +kernel)) (certificate 9875000 (by decide +kernel)))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 18000000 in
lemma span80 : Good 10000000 12500000 :=
  (join (join (join (join (certificate 10000000 (by decide +kernel)) (certificate 10125000 (by decide +kernel)))
    (join (certificate 10250000 (by decide +kernel))
    (join (certificate 10375000 (by decide +kernel)) (certificate 10500000 (by decide +kernel)))))
    (join (join (certificate 10625000 (by decide +kernel)) (certificate 10750000 (by decide +kernel)))
    (join (certificate 10875000 (by decide +kernel))
    (join (certificate 11000000 (by decide +kernel)) (certificate 11125000 (by decide +kernel))))))
    (join (join (join (certificate 11250000 (by decide +kernel)) (certificate 11375000 (by decide +kernel)))
    (join (certificate 11500000 (by decide +kernel))
    (join (certificate 11625000 (by decide +kernel)) (certificate 11750000 (by decide +kernel)))))
    (join (join (certificate 11875000 (by decide +kernel)) (certificate 12000000 (by decide +kernel)))
    (join (certificate 12125000 (by decide +kernel))
    (join (certificate 12250000 (by decide +kernel)) (certificate 12375000 (by decide +kernel)))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 18000000 in
lemma span100 : Good 12500000 15000000 :=
  (join (join (join (join (certificate 12500000 (by decide +kernel)) (certificate 12625000 (by decide +kernel)))
    (join (certificate 12750000 (by decide +kernel))
    (join (certificate 12875000 (by decide +kernel)) (certificate 13000000 (by decide +kernel)))))
    (join (join (certificate 13125000 (by decide +kernel)) (certificate 13250000 (by decide +kernel)))
    (join (certificate 13375000 (by decide +kernel))
    (join (certificate 13500000 (by decide +kernel)) (certificate 13625000 (by decide +kernel))))))
    (join (join (join (certificate 13750000 (by decide +kernel)) (certificate 13875000 (by decide +kernel)))
    (join (certificate 14000000 (by decide +kernel))
    (join (certificate 14125000 (by decide +kernel)) (certificate 14250000 (by decide +kernel)))))
    (join (join (certificate 14375000 (by decide +kernel)) (certificate 14500000 (by decide +kernel)))
    (join (certificate 14625000 (by decide +kernel))
    (join (certificate 14750000 (by decide +kernel)) (certificate 14875000 (by decide +kernel)))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 18000000 in
lemma span120 : Good 15000000 17500000 :=
  (join (join (join (join (certificate 15000000 (by decide +kernel)) (certificate 15125000 (by decide +kernel)))
    (join (certificate 15250000 (by decide +kernel))
    (join (certificate 15375000 (by decide +kernel)) (certificate 15500000 (by decide +kernel)))))
    (join (join (certificate 15625000 (by decide +kernel)) (certificate 15750000 (by decide +kernel)))
    (join (certificate 15875000 (by decide +kernel))
    (join (certificate 16000000 (by decide +kernel)) (certificate 16125000 (by decide +kernel))))))
    (join (join (join (certificate 16250000 (by decide +kernel)) (certificate 16375000 (by decide +kernel)))
    (join (certificate 16500000 (by decide +kernel))
    (join (certificate 16625000 (by decide +kernel)) (certificate 16750000 (by decide +kernel)))))
    (join (join (certificate 16875000 (by decide +kernel)) (certificate 17000000 (by decide +kernel)))
    (join (certificate 17125000 (by decide +kernel))
    (join (certificate 17250000 (by decide +kernel)) (certificate 17375000 (by decide +kernel)))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 18000000 in
lemma span140 : Good 17500000 20000000 :=
  (join (join (join (join (certificate 17500000 (by decide +kernel)) (certificate 17625000 (by decide +kernel)))
    (join (certificate 17750000 (by decide +kernel))
    (join (certificate 17875000 (by decide +kernel)) (certificate 18000000 (by decide +kernel)))))
    (join (join (certificate 18125000 (by decide +kernel)) (certificate 18250000 (by decide +kernel)))
    (join (certificate 18375000 (by decide +kernel))
    (join (certificate 18500000 (by decide +kernel)) (certificate 18625000 (by decide +kernel))))))
    (join (join (join (certificate 18750000 (by decide +kernel)) (certificate 18875000 (by decide +kernel)))
    (join (certificate 19000000 (by decide +kernel))
    (join (certificate 19125000 (by decide +kernel)) (certificate 19250000 (by decide +kernel)))))
    (join (join (certificate 19375000 (by decide +kernel)) (certificate 19500000 (by decide +kernel)))
    (join (certificate 19625000 (by decide +kernel))
    (join (certificate 19750000 (by decide +kernel)) (certificate 19875000 (by decide +kernel)))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 18000000 in
lemma span160 : Good 20000000 22500000 :=
  (join (join (join (join (certificate 20000000 (by decide +kernel)) (certificate 20125000 (by decide +kernel)))
    (join (certificate 20250000 (by decide +kernel))
    (join (certificate 20375000 (by decide +kernel)) (certificate 20500000 (by decide +kernel)))))
    (join (join (certificate 20625000 (by decide +kernel)) (certificate 20750000 (by decide +kernel)))
    (join (certificate 20875000 (by decide +kernel))
    (join (certificate 21000000 (by decide +kernel)) (certificate 21125000 (by decide +kernel))))))
    (join (join (join (certificate 21250000 (by decide +kernel)) (certificate 21375000 (by decide +kernel)))
    (join (certificate 21500000 (by decide +kernel))
    (join (certificate 21625000 (by decide +kernel)) (certificate 21750000 (by decide +kernel)))))
    (join (join (certificate 21875000 (by decide +kernel)) (certificate 22000000 (by decide +kernel)))
    (join (certificate 22125000 (by decide +kernel))
    (join (certificate 22250000 (by decide +kernel)) (certificate 22375000 (by decide +kernel)))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 18000000 in
lemma span180 : Good 22500000 25000000 :=
  (join (join (join (join (certificate 22500000 (by decide +kernel)) (certificate 22625000 (by decide +kernel)))
    (join (certificate 22750000 (by decide +kernel))
    (join (certificate 22875000 (by decide +kernel)) (certificate 23000000 (by decide +kernel)))))
    (join (join (certificate 23125000 (by decide +kernel)) (certificate 23250000 (by decide +kernel)))
    (join (certificate 23375000 (by decide +kernel))
    (join (certificate 23500000 (by decide +kernel)) (certificate 23625000 (by decide +kernel))))))
    (join (join (join (certificate 23750000 (by decide +kernel)) (certificate 23875000 (by decide +kernel)))
    (join (certificate 24000000 (by decide +kernel))
    (join (certificate 24125000 (by decide +kernel)) (certificate 24250000 (by decide +kernel)))))
    (join (join (certificate 24375000 (by decide +kernel)) (certificate 24500000 (by decide +kernel)))
    (join (certificate 24625000 (by decide +kernel))
    (join (certificate 24750000 (by decide +kernel)) (certificate 24875000 (by decide +kernel)))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 18000000 in
lemma span200 : Good 25000000 27500000 :=
  (join (join (join (join (certificate 25000000 (by decide +kernel)) (certificate 25125000 (by decide +kernel)))
    (join (certificate 25250000 (by decide +kernel))
    (join (certificate 25375000 (by decide +kernel)) (certificate 25500000 (by decide +kernel)))))
    (join (join (certificate 25625000 (by decide +kernel)) (certificate 25750000 (by decide +kernel)))
    (join (certificate 25875000 (by decide +kernel))
    (join (certificate 26000000 (by decide +kernel)) (certificate 26125000 (by decide +kernel))))))
    (join (join (join (certificate 26250000 (by decide +kernel)) (certificate 26375000 (by decide +kernel)))
    (join (certificate 26500000 (by decide +kernel))
    (join (certificate 26625000 (by decide +kernel)) (certificate 26750000 (by decide +kernel)))))
    (join (join (certificate 26875000 (by decide +kernel)) (certificate 27000000 (by decide +kernel)))
    (join (certificate 27125000 (by decide +kernel))
    (join (certificate 27250000 (by decide +kernel)) (certificate 27375000 (by decide +kernel)))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 18000000 in
lemma span220 : Good 27500000 30000000 :=
  (join (join (join (join (certificate 27500000 (by decide +kernel)) (certificate 27625000 (by decide +kernel)))
    (join (certificate 27750000 (by decide +kernel))
    (join (certificate 27875000 (by decide +kernel)) (certificate 28000000 (by decide +kernel)))))
    (join (join (certificate 28125000 (by decide +kernel)) (certificate 28250000 (by decide +kernel)))
    (join (certificate 28375000 (by decide +kernel))
    (join (certificate 28500000 (by decide +kernel)) (certificate 28625000 (by decide +kernel))))))
    (join (join (join (certificate 28750000 (by decide +kernel)) (certificate 28875000 (by decide +kernel)))
    (join (certificate 29000000 (by decide +kernel))
    (join (certificate 29125000 (by decide +kernel)) (certificate 29250000 (by decide +kernel)))))
    (join (join (certificate 29375000 (by decide +kernel)) (certificate 29500000 (by decide +kernel)))
    (join (certificate 29625000 (by decide +kernel))
    (join (certificate 29750000 (by decide +kernel)) (certificate 29875000 (by decide +kernel)))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 18000000 in
lemma span240 : Good 30000000 32500000 :=
  (join (join (join (join (certificate 30000000 (by decide +kernel)) (certificate 30125000 (by decide +kernel)))
    (join (certificate 30250000 (by decide +kernel))
    (join (certificate 30375000 (by decide +kernel)) (certificate 30500000 (by decide +kernel)))))
    (join (join (certificate 30625000 (by decide +kernel)) (certificate 30750000 (by decide +kernel)))
    (join (certificate 30875000 (by decide +kernel))
    (join (certificate 31000000 (by decide +kernel)) (certificate 31125000 (by decide +kernel))))))
    (join (join (join (certificate 31250000 (by decide +kernel)) (certificate 31375000 (by decide +kernel)))
    (join (certificate 31500000 (by decide +kernel))
    (join (certificate 31625000 (by decide +kernel)) (certificate 31750000 (by decide +kernel)))))
    (join (join (certificate 31875000 (by decide +kernel)) (certificate 32000000 (by decide +kernel)))
    (join (certificate 32125000 (by decide +kernel))
    (join (certificate 32250000 (by decide +kernel)) (certificate 32375000 (by decide +kernel)))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 18000000 in
lemma span260 : Good 32500000 35000000 :=
  (join (join (join (join (certificate 32500000 (by decide +kernel)) (certificate 32625000 (by decide +kernel)))
    (join (certificate 32750000 (by decide +kernel))
    (join (certificate 32875000 (by decide +kernel)) (certificate 33000000 (by decide +kernel)))))
    (join (join (certificate 33125000 (by decide +kernel)) (certificate 33250000 (by decide +kernel)))
    (join (certificate 33375000 (by decide +kernel))
    (join (certificate 33500000 (by decide +kernel)) (certificate 33625000 (by decide +kernel))))))
    (join (join (join (certificate 33750000 (by decide +kernel)) (certificate 33875000 (by decide +kernel)))
    (join (certificate 34000000 (by decide +kernel))
    (join (certificate 34125000 (by decide +kernel)) (certificate 34250000 (by decide +kernel)))))
    (join (join (certificate 34375000 (by decide +kernel)) (certificate 34500000 (by decide +kernel)))
    (join (certificate 34625000 (by decide +kernel))
    (join (certificate 34750000 (by decide +kernel)) (certificate 34875000 (by decide +kernel)))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 18000000 in
lemma span280 : Good 35000000 37500000 :=
  (join (join (join (join (certificate 35000000 (by decide +kernel)) (certificate 35125000 (by decide +kernel)))
    (join (certificate 35250000 (by decide +kernel))
    (join (certificate 35375000 (by decide +kernel)) (certificate 35500000 (by decide +kernel)))))
    (join (join (certificate 35625000 (by decide +kernel)) (certificate 35750000 (by decide +kernel)))
    (join (certificate 35875000 (by decide +kernel))
    (join (certificate 36000000 (by decide +kernel)) (certificate 36125000 (by decide +kernel))))))
    (join (join (join (certificate 36250000 (by decide +kernel)) (certificate 36375000 (by decide +kernel)))
    (join (certificate 36500000 (by decide +kernel))
    (join (certificate 36625000 (by decide +kernel)) (certificate 36750000 (by decide +kernel)))))
    (join (join (certificate 36875000 (by decide +kernel)) (certificate 37000000 (by decide +kernel)))
    (join (certificate 37125000 (by decide +kernel))
    (join (certificate 37250000 (by decide +kernel)) (certificate 37375000 (by decide +kernel)))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 18000000 in
lemma span300 : Good 37500000 40000000 :=
  (join (join (join (join (certificate 37500000 (by decide +kernel)) (certificate 37625000 (by decide +kernel)))
    (join (certificate 37750000 (by decide +kernel))
    (join (certificate 37875000 (by decide +kernel)) (certificate 38000000 (by decide +kernel)))))
    (join (join (certificate 38125000 (by decide +kernel)) (certificate 38250000 (by decide +kernel)))
    (join (certificate 38375000 (by decide +kernel))
    (join (certificate 38500000 (by decide +kernel)) (certificate 38625000 (by decide +kernel))))))
    (join (join (join (certificate 38750000 (by decide +kernel)) (certificate 38875000 (by decide +kernel)))
    (join (certificate 39000000 (by decide +kernel))
    (join (certificate 39125000 (by decide +kernel)) (certificate 39250000 (by decide +kernel)))))
    (join (join (certificate 39375000 (by decide +kernel)) (certificate 39500000 (by decide +kernel)))
    (join (certificate 39625000 (by decide +kernel))
    (join (certificate 39750000 (by decide +kernel)) (certificate 39875000 (by decide +kernel)))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 18000000 in
lemma span320 : Good 40000000 42500000 :=
  (join (join (join (join (certificate 40000000 (by decide +kernel)) (certificate 40125000 (by decide +kernel)))
    (join (certificate 40250000 (by decide +kernel))
    (join (certificate 40375000 (by decide +kernel)) (certificate 40500000 (by decide +kernel)))))
    (join (join (certificate 40625000 (by decide +kernel)) (certificate 40750000 (by decide +kernel)))
    (join (certificate 40875000 (by decide +kernel))
    (join (certificate 41000000 (by decide +kernel)) (certificate 41125000 (by decide +kernel))))))
    (join (join (join (certificate 41250000 (by decide +kernel)) (certificate 41375000 (by decide +kernel)))
    (join (certificate 41500000 (by decide +kernel))
    (join (certificate 41625000 (by decide +kernel)) (certificate 41750000 (by decide +kernel)))))
    (join (join (certificate 41875000 (by decide +kernel)) (certificate 42000000 (by decide +kernel)))
    (join (certificate 42125000 (by decide +kernel))
    (join (certificate 42250000 (by decide +kernel)) (certificate 42375000 (by decide +kernel)))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 18000000 in
lemma span340 : Good 42500000 45000000 :=
  (join (join (join (join (certificate 42500000 (by decide +kernel)) (certificate 42625000 (by decide +kernel)))
    (join (certificate 42750000 (by decide +kernel))
    (join (certificate 42875000 (by decide +kernel)) (certificate 43000000 (by decide +kernel)))))
    (join (join (certificate 43125000 (by decide +kernel)) (certificate 43250000 (by decide +kernel)))
    (join (certificate 43375000 (by decide +kernel))
    (join (certificate 43500000 (by decide +kernel)) (certificate 43625000 (by decide +kernel))))))
    (join (join (join (certificate 43750000 (by decide +kernel)) (certificate 43875000 (by decide +kernel)))
    (join (certificate 44000000 (by decide +kernel))
    (join (certificate 44125000 (by decide +kernel)) (certificate 44250000 (by decide +kernel)))))
    (join (join (certificate 44375000 (by decide +kernel)) (certificate 44500000 (by decide +kernel)))
    (join (certificate 44625000 (by decide +kernel))
    (join (certificate 44750000 (by decide +kernel)) (certificate 44875000 (by decide +kernel)))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 18000000 in
lemma span360 : Good 45000000 47500000 :=
  (join (join (join (join (certificate 45000000 (by decide +kernel)) (certificate 45125000 (by decide +kernel)))
    (join (certificate 45250000 (by decide +kernel))
    (join (certificate 45375000 (by decide +kernel)) (certificate 45500000 (by decide +kernel)))))
    (join (join (certificate 45625000 (by decide +kernel)) (certificate 45750000 (by decide +kernel)))
    (join (certificate 45875000 (by decide +kernel))
    (join (certificate 46000000 (by decide +kernel)) (certificate 46125000 (by decide +kernel))))))
    (join (join (join (certificate 46250000 (by decide +kernel)) (certificate 46375000 (by decide +kernel)))
    (join (certificate 46500000 (by decide +kernel))
    (join (certificate 46625000 (by decide +kernel)) (certificate 46750000 (by decide +kernel)))))
    (join (join (certificate 46875000 (by decide +kernel)) (certificate 47000000 (by decide +kernel)))
    (join (certificate 47125000 (by decide +kernel))
    (join (certificate 47250000 (by decide +kernel)) (certificate 47375000 (by decide +kernel)))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 18000000 in
lemma span380 : Good 47500000 50000000 :=
  (join (join (join (join (certificate 47500000 (by decide +kernel)) (certificate 47625000 (by decide +kernel)))
    (join (certificate 47750000 (by decide +kernel))
    (join (certificate 47875000 (by decide +kernel)) (certificate 48000000 (by decide +kernel)))))
    (join (join (certificate 48125000 (by decide +kernel)) (certificate 48250000 (by decide +kernel)))
    (join (certificate 48375000 (by decide +kernel))
    (join (certificate 48500000 (by decide +kernel)) (certificate 48625000 (by decide +kernel))))))
    (join (join (join (certificate 48750000 (by decide +kernel)) (certificate 48875000 (by decide +kernel)))
    (join (certificate 49000000 (by decide +kernel))
    (join (certificate 49125000 (by decide +kernel)) (certificate 49250000 (by decide +kernel)))))
    (join (join (certificate 49375000 (by decide +kernel)) (certificate 49500000 (by decide +kernel)))
    (join (certificate 49625000 (by decide +kernel))
    (join (certificate 49750000 (by decide +kernel)) (certificate 49875000 (by decide +kernel)))))))

theorem coverage : Good 0 50000000 :=
  (join (join (join (join span0 span20) (join span40 (join span60 span80))) (join (join span100 span120) (join span140 (join span160 span180)))) (join (join (join span200 span220) (join span240 (join span260 span280))) (join (join span300 span320) (join span340 (join span360 span380)))))

end OddPairs

theorem OMA.solution : OMA.R_oeis_a006881_R2_H1_R1.H3 := by
  intro n lo hi hn h3 _ _ _ _ _ _ _ _ _
  obtain ⟨p,hp,hu,hq,hr⟩ :=
    OddPairs.coverage (n/2-3) (by omega) (by omega) (by omega)
  let r := 2*(n/2-3)+6-p
  have hpr : Nat.Prime r := hr
  have he : n = p+r := by unfold r; omega
  have hr' : 3 < r := by omega
  have hp' : p ≠ 3 := by
    rintro rfl
    exact h3 (by rwa [show n-3=r by omega])
  have aux (k : ℕ) (hk : k.Prime) (hl : 3 < k) : k % 6 = 1 ∨ k % 6 = 5 := by
    have ha : ¬ 2 ∣ k := fun he => by
      rcases (Nat.dvd_prime hk).mp he with h|h <;> omega
    have hb : ¬ 3 ∣ k := fun he => by
      rcases (Nat.dvd_prime hk).mp he with h|h <;> omega
    omega
  have u := aux p hq (by omega)
  have v := aux r hpr hr'
  exact ⟨p,r,hq,hpr,by omega,by omega,he⟩
