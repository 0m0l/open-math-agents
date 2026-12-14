import OMAReductions.R_oeis_a103959_R1
import Mathlib

/-!
# Proof of oeis-a103959.R1.H1

Verifies for every `1 ≤ n ≤ 3000` an explicit prime `p ≤ prime n` such that
`prime n * p - 2` is prime, using a kernel-`rfl` prime table (`Nat.nth_count`, zero
`native_decide`) and `6k±1` trial division.
-/

namespace OEIS_A103959_H1

open OMA.S_oeis_a103959

private def noDiv6Fast (n d fuel : ℕ) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    if n < d * d then true
    else
      decide (n % d ≠ 0) &&
      (decide (n % (d + 2) ≠ 0) &&
      (decide (n % (d + 6) ≠ 0) &&
      (decide (n % (d + 8) ≠ 0) &&
      (decide (n % (d + 12) ≠ 0) &&
      (decide (n % (d + 14) ≠ 0) &&
      noDiv6Fast n (d + 18) fuel)))))

private theorem noDiv6Fast_sound (n d fuel : ℕ) (hd : 5 ≤ d) (hd6 : d % 6 = 5)
    (h : noDiv6Fast n d fuel = true) :
    ∀ k, d ≤ k → (k % 6 = 1 ∨ k % 6 = 5) → k * k ≤ n → ¬ k ∣ n := by
  induction fuel generalizing d with
  | zero => simp [noDiv6Fast] at h
  | succ f ih =>
    unfold noDiv6Fast at h
    split_ifs at h with hlt
    · intro k hdk _ hk2
      have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨h0, h2, h6, h8, h12, h14, hrec⟩
      intro k hdk hk6 hk2 hdkn
      by_cases h18 : d + 18 ≤ k
      · exact ih (d + 18) (by omega) (by omega) hrec k h18 hk6 hk2 hdkn
      · have hmod := Nat.mod_eq_zero_of_dvd hdkn
        have hcases : k = d ∨ k = d + 2 ∨ k = d + 6 ∨ k = d + 8 ∨ k = d + 12 ∨ k = d + 14 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction

private def noDiv6 (n d fuel : ℕ) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    if n < d * d then true
    else if n % d = 0 then false
    else if n < (d + 2) * (d + 2) then true
    else if n % (d + 2) = 0 then false
    else noDiv6 n (d + 6) fuel

private theorem noDiv6_sound (n d fuel : ℕ) (hd : 5 ≤ d) (hd6 : d % 6 = 5)
    (h : noDiv6 n d fuel = true) :
    ∀ k, d ≤ k → (k % 6 = 1 ∨ k % 6 = 5) → k * k ≤ n → ¬ k ∣ n := by
  induction fuel generalizing d with
  | zero => simp [noDiv6] at h
  | succ f ih =>
    unfold noDiv6 at h
    split_ifs at h with hlt1 hdvd1 hlt2 hdvd2
    · intro k hdk _ hk2
      have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · intro k hdk hk6 hk2 hdkn
      rcases eq_or_lt_of_le hdk with rfl | hkgt
      · exact hdvd1 (Nat.mod_eq_zero_of_dvd hdkn)
      · have hkge : d + 2 ≤ k := by omega
        have hkge' : (d + 2) * (d + 2) ≤ k * k := Nat.mul_le_mul hkge hkge
        omega
    · intro k hdk hk6 hk2 hdkn
      rcases eq_or_lt_of_le hdk with rfl | hkgt
      · exact hdvd1 (Nat.mod_eq_zero_of_dvd hdkn)
      · have hkge : d + 2 ≤ k := by omega
        rcases eq_or_lt_of_le hkge with heq | hkgt2
        · rw [← heq] at hdkn
          exact hdvd2 (Nat.mod_eq_zero_of_dvd hdkn)
        · have hkge6 : d + 6 ≤ k := by omega
          exact ih (d + 6) (by omega) (by omega) h k hkge6 hk6 hk2 hdkn

private theorem noDiv6_complete_aux (n d fuel : ℕ) (hp : n.Prime) (hn5 : 5 ≤ n)
    (hd : 5 ≤ d) (hd6 : d % 6 = 5) (hdn : d ≤ n) (hfuel : n < d + 6 * fuel) :
    noDiv6 n d fuel = true := by
  induction fuel generalizing d with
  | zero => omega
  | succ f ih =>
    unfold noDiv6
    split_ifs with hlt1 hdvd1 hlt2 hdvd2
    · rfl
    · exfalso
      have hdvdn : d ∣ n := Nat.dvd_of_mod_eq_zero hdvd1
      rcases hp.eq_one_or_self_of_dvd d hdvdn with hd1 | hdn_eq
      · omega
      · rw [hdn_eq] at hlt1; nlinarith
    · rfl
    · exfalso
      have hdvdn : (d + 2) ∣ n := Nat.dvd_of_mod_eq_zero hdvd2
      rcases hp.eq_one_or_self_of_dvd (d + 2) hdvdn with hd1 | hdn_eq
      · omega
      · rw [hdn_eq] at hlt2; nlinarith
    · have hdsq2 : (d + 2) * (d + 2) ≤ n := by omega
      have hdn' : d + 6 ≤ n := by nlinarith
      exact ih (d + 6) (by omega) (by omega) hdn' (by omega)

private def isPrimeBool (n : ℕ) : Bool :=
  (n == 2) || (n == 3) || (decide (5 ≤ n) && decide (n % 2 = 1) && decide (n % 3 ≠ 0) && noDiv6Fast n 5 145)

private theorem isPrimeBool_sound {n : ℕ} (h : isPrimeBool n = true) : n.Prime := by
  simp only [isPrimeBool, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (rfl | rfl) | ⟨⟨⟨hn5, hn2⟩, hn3⟩, hnd⟩
  · exact Nat.prime_two
  · exact Nat.prime_three
  · rw [Nat.prime_def_lt']
    refine ⟨by omega, fun k hk2 hkn hd => ?_⟩
    have hnot2 : ¬ 2 ∣ k := fun hk => by have := hk.trans hd; omega
    have hnot3 : ¬ 3 ∣ k := fun hk => by have := hk.trans hd; omega
    have hk6 : k % 6 = 1 ∨ k % 6 = 5 := by omega
    have hnd_s := noDiv6Fast_sound n 5 145 (by omega) (by omega) hnd
    by_cases hsq : k * k ≤ n
    · exact hnd_s k (by omega) hk6 hsq hd
    · obtain ⟨m, hm⟩ := hd
      have hm2 : 2 ≤ m := by nlinarith
      have hm6 : m % 6 = 1 ∨ m % 6 = 5 := by
        have h2m : ¬ 2 ∣ m := fun h2 => by
          have : 2 ∣ n := hm ▸ dvd_mul_of_dvd_right h2 k; omega
        have h3m : ¬ 3 ∣ m := fun h3 => by
          have : 3 ∣ n := hm ▸ dvd_mul_of_dvd_right h3 k; omega
        omega
      exact hnd_s m (by omega) hm6 (by nlinarith) ⟨k, by rw [hm, mul_comm]⟩

private def isPrimeSmall (n : ℕ) : Bool :=
  (n == 2) || (n == 3) || (decide (5 ≤ n) && decide (n % 2 = 1) && decide (n % 3 ≠ 0) && noDiv6 n 5 n)

private theorem isPrimeSmall_iff (n : ℕ) : isPrimeSmall n = true ↔ n.Prime := by
  constructor
  · intro h
    simp only [isPrimeSmall, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with (rfl | rfl) | ⟨⟨⟨hn5, hn2⟩, hn3⟩, hnd⟩
    · exact Nat.prime_two
    · exact Nat.prime_three
    · by_contra hnp
      have hm := Nat.minFac_prime (by omega : n ≠ 1)
      have hmsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
      have hm_dvd : n.minFac ∣ n := Nat.minFac_dvd n
      have hm_n2 : n.minFac % 2 ≠ 0 := by
        intro h; have := Nat.dvd_of_mod_eq_zero h
        rcases hm.eq_one_or_self_of_dvd 2 this with h1 | h2; omega
        have := h2 ▸ hm_dvd; omega
      have hm_n3 : n.minFac % 3 ≠ 0 := by
        intro h; have := Nat.dvd_of_mod_eq_zero h
        rcases hm.eq_one_or_self_of_dvd 3 this with h1 | h3; omega
        have := h3 ▸ hm_dvd; omega
      have hm5 : 5 ≤ n.minFac := by have := hm.two_le; omega
      have hm6 : n.minFac % 6 = 1 ∨ n.minFac % 6 = 5 := by omega
      exact noDiv6_sound n 5 n (by omega) (by omega) hnd n.minFac hm5 hm6 (by nlinarith) hm_dvd
  · intro hp
    simp only [isPrimeSmall, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]
    rcases eq_or_ne n 2 with rfl | hn2
    · left; left; rfl
    · rcases eq_or_ne n 3 with rfl | hn3
      · left; right; rfl
      · right
        have hnd2 : ¬ 2 ∣ n := fun h => by rcases hp.eq_one_or_self_of_dvd 2 h with _ | _ <;> omega
        have hnd3 : ¬ 3 ∣ n := fun h => by rcases hp.eq_one_or_self_of_dvd 3 h with _ | _ <;> omega
        have hn_m2 : n % 2 = 1 := by have h := mt Nat.dvd_of_mod_eq_zero hnd2; omega
        have hn_m3 : n % 3 ≠ 0 := mt Nat.dvd_of_mod_eq_zero hnd3
        have hn5 : 5 ≤ n := by have := hp.two_le; omega
        exact ⟨⟨⟨hn5, hn_m2⟩, hn_m3⟩, noDiv6_complete_aux n 5 n hp hn5 (by omega) (by omega) hn5 (by omega)⟩

private def primeTbl0 : List (List ℕ) :=
  [
    [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131],
    [137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311],
    [313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503],
    [509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719],
    [727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941],
    [947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163],
    [1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423],
    [1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619],
    [1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877],
    [1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129],
    [2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377],
    [2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657],
    [2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861],
    [2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167],
    [3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413],
    [3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671],
    [3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923],
    [3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211],
    [4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481],
    [4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751],
    [4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011],
    [5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309],
    [5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573],
    [5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849],
    [5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133],
    [6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379],
    [6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701],
    [6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971],
    [6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253],
    [7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561],
    [7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853],
    [7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123, 8147, 8161]
  ]

private def primeTbl1 : List (List ℕ) :=
  [
    [8167, 8171, 8179, 8191, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291, 8293, 8297, 8311, 8317, 8329, 8353, 8363, 8369, 8377, 8387, 8389, 8419, 8423, 8429, 8431, 8443],
    [8447, 8461, 8467, 8501, 8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8599, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731],
    [8737, 8741, 8747, 8753, 8761, 8779, 8783, 8803, 8807, 8819, 8821, 8831, 8837, 8839, 8849, 8861, 8863, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011],
    [9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9199, 9203, 9209, 9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311],
    [9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9403, 9413, 9419, 9421, 9431, 9433, 9437, 9439, 9461, 9463, 9467, 9473, 9479, 9491, 9497, 9511, 9521, 9533, 9539, 9547, 9551, 9587],
    [9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9661, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9743, 9749, 9767, 9769, 9781, 9787, 9791, 9803, 9811, 9817, 9829, 9833, 9839, 9851, 9857],
    [9859, 9871, 9883, 9887, 9901, 9907, 9923, 9929, 9931, 9941, 9949, 9967, 9973, 10007, 10009, 10037, 10039, 10061, 10067, 10069, 10079, 10091, 10093, 10099, 10103, 10111, 10133, 10139, 10141, 10151, 10159, 10163],
    [10169, 10177, 10181, 10193, 10211, 10223, 10243, 10247, 10253, 10259, 10267, 10271, 10273, 10289, 10301, 10303, 10313, 10321, 10331, 10333, 10337, 10343, 10357, 10369, 10391, 10399, 10427, 10429, 10433, 10453, 10457, 10459],
    [10463, 10477, 10487, 10499, 10501, 10513, 10529, 10531, 10559, 10567, 10589, 10597, 10601, 10607, 10613, 10627, 10631, 10639, 10651, 10657, 10663, 10667, 10687, 10691, 10709, 10711, 10723, 10729, 10733, 10739, 10753, 10771],
    [10781, 10789, 10799, 10831, 10837, 10847, 10853, 10859, 10861, 10867, 10883, 10889, 10891, 10903, 10909, 10937, 10939, 10949, 10957, 10973, 10979, 10987, 10993, 11003, 11027, 11047, 11057, 11059, 11069, 11071, 11083, 11087],
    [11093, 11113, 11117, 11119, 11131, 11149, 11159, 11161, 11171, 11173, 11177, 11197, 11213, 11239, 11243, 11251, 11257, 11261, 11273, 11279, 11287, 11299, 11311, 11317, 11321, 11329, 11351, 11353, 11369, 11383, 11393, 11399],
    [11411, 11423, 11437, 11443, 11447, 11467, 11471, 11483, 11489, 11491, 11497, 11503, 11519, 11527, 11549, 11551, 11579, 11587, 11593, 11597, 11617, 11621, 11633, 11657, 11677, 11681, 11689, 11699, 11701, 11717, 11719, 11731],
    [11743, 11777, 11779, 11783, 11789, 11801, 11807, 11813, 11821, 11827, 11831, 11833, 11839, 11863, 11867, 11887, 11897, 11903, 11909, 11923, 11927, 11933, 11939, 11941, 11953, 11959, 11969, 11971, 11981, 11987, 12007, 12011],
    [12037, 12041, 12043, 12049, 12071, 12073, 12097, 12101, 12107, 12109, 12113, 12119, 12143, 12149, 12157, 12161, 12163, 12197, 12203, 12211, 12227, 12239, 12241, 12251, 12253, 12263, 12269, 12277, 12281, 12289, 12301, 12323],
    [12329, 12343, 12347, 12373, 12377, 12379, 12391, 12401, 12409, 12413, 12421, 12433, 12437, 12451, 12457, 12473, 12479, 12487, 12491, 12497, 12503, 12511, 12517, 12527, 12539, 12541, 12547, 12553, 12569, 12577, 12583, 12589],
    [12601, 12611, 12613, 12619, 12637, 12641, 12647, 12653, 12659, 12671, 12689, 12697, 12703, 12713, 12721, 12739, 12743, 12757, 12763, 12781, 12791, 12799, 12809, 12821, 12823, 12829, 12841, 12853, 12889, 12893, 12899, 12907],
    [12911, 12917, 12919, 12923, 12941, 12953, 12959, 12967, 12973, 12979, 12983, 13001, 13003, 13007, 13009, 13033, 13037, 13043, 13049, 13063, 13093, 13099, 13103, 13109, 13121, 13127, 13147, 13151, 13159, 13163, 13171, 13177],
    [13183, 13187, 13217, 13219, 13229, 13241, 13249, 13259, 13267, 13291, 13297, 13309, 13313, 13327, 13331, 13337, 13339, 13367, 13381, 13397, 13399, 13411, 13417, 13421, 13441, 13451, 13457, 13463, 13469, 13477, 13487, 13499],
    [13513, 13523, 13537, 13553, 13567, 13577, 13591, 13597, 13613, 13619, 13627, 13633, 13649, 13669, 13679, 13681, 13687, 13691, 13693, 13697, 13709, 13711, 13721, 13723, 13729, 13751, 13757, 13759, 13763, 13781, 13789, 13799],
    [13807, 13829, 13831, 13841, 13859, 13873, 13877, 13879, 13883, 13901, 13903, 13907, 13913, 13921, 13931, 13933, 13963, 13967, 13997, 13999, 14009, 14011, 14029, 14033, 14051, 14057, 14071, 14081, 14083, 14087, 14107, 14143],
    [14149, 14153, 14159, 14173, 14177, 14197, 14207, 14221, 14243, 14249, 14251, 14281, 14293, 14303, 14321, 14323, 14327, 14341, 14347, 14369, 14387, 14389, 14401, 14407, 14411, 14419, 14423, 14431, 14437, 14447, 14449, 14461],
    [14479, 14489, 14503, 14519, 14533, 14537, 14543, 14549, 14551, 14557, 14561, 14563, 14591, 14593, 14621, 14627, 14629, 14633, 14639, 14653, 14657, 14669, 14683, 14699, 14713, 14717, 14723, 14731, 14737, 14741, 14747, 14753],
    [14759, 14767, 14771, 14779, 14783, 14797, 14813, 14821, 14827, 14831, 14843, 14851, 14867, 14869, 14879, 14887, 14891, 14897, 14923, 14929, 14939, 14947, 14951, 14957, 14969, 14983, 15013, 15017, 15031, 15053, 15061, 15073],
    [15077, 15083, 15091, 15101, 15107, 15121, 15131, 15137, 15139, 15149, 15161, 15173, 15187, 15193, 15199, 15217, 15227, 15233, 15241, 15259, 15263, 15269, 15271, 15277, 15287, 15289, 15299, 15307, 15313, 15319, 15329, 15331],
    [15349, 15359, 15361, 15373, 15377, 15383, 15391, 15401, 15413, 15427, 15439, 15443, 15451, 15461, 15467, 15473, 15493, 15497, 15511, 15527, 15541, 15551, 15559, 15569, 15581, 15583, 15601, 15607, 15619, 15629, 15641, 15643],
    [15647, 15649, 15661, 15667, 15671, 15679, 15683, 15727, 15731, 15733, 15737, 15739, 15749, 15761, 15767, 15773, 15787, 15791, 15797, 15803, 15809, 15817, 15823, 15859, 15877, 15881, 15887, 15889, 15901, 15907, 15913, 15919],
    [15923, 15937, 15959, 15971, 15973, 15991, 16001, 16007, 16033, 16057, 16061, 16063, 16067, 16069, 16073, 16087, 16091, 16097, 16103, 16111, 16127, 16139, 16141, 16183, 16187, 16189, 16193, 16217, 16223, 16229, 16231, 16249],
    [16253, 16267, 16273, 16301, 16319, 16333, 16339, 16349, 16361, 16363, 16369, 16381, 16411, 16417, 16421, 16427, 16433, 16447, 16451, 16453, 16477, 16481, 16487, 16493, 16519, 16529, 16547, 16553, 16561, 16567, 16573, 16603],
    [16607, 16619, 16631, 16633, 16649, 16651, 16657, 16661, 16673, 16691, 16693, 16699, 16703, 16729, 16741, 16747, 16759, 16763, 16787, 16811, 16823, 16829, 16831, 16843, 16871, 16879, 16883, 16889, 16901, 16903, 16921, 16927],
    [16931, 16937, 16943, 16963, 16979, 16981, 16987, 16993, 17011, 17021, 17027, 17029, 17033, 17041, 17047, 17053, 17077, 17093, 17099, 17107, 17117, 17123, 17137, 17159, 17167, 17183, 17189, 17191, 17203, 17207, 17209, 17231],
    [17239, 17257, 17291, 17293, 17299, 17317, 17321, 17327, 17333, 17341, 17351, 17359, 17377, 17383, 17387, 17389, 17393, 17401, 17417, 17419, 17431, 17443, 17449, 17467, 17471, 17477, 17483, 17489, 17491, 17497, 17509, 17519],
    [17539, 17551, 17569, 17573, 17579, 17581, 17597, 17599, 17609, 17623, 17627, 17657, 17659, 17669, 17681, 17683, 17707, 17713, 17729, 17737, 17747, 17749, 17761, 17783, 17789, 17791, 17807, 17827, 17837, 17839, 17851, 17863]
  ]

private def primeTbl2 : List (List ℕ) :=
  [
    [17881, 17891, 17903, 17909, 17911, 17921, 17923, 17929, 17939, 17957, 17959, 17971, 17977, 17981, 17987, 17989, 18013, 18041, 18043, 18047, 18049, 18059, 18061, 18077, 18089, 18097, 18119, 18121, 18127, 18131, 18133, 18143],
    [18149, 18169, 18181, 18191, 18199, 18211, 18217, 18223, 18229, 18233, 18251, 18253, 18257, 18269, 18287, 18289, 18301, 18307, 18311, 18313, 18329, 18341, 18353, 18367, 18371, 18379, 18397, 18401, 18413, 18427, 18433, 18439],
    [18443, 18451, 18457, 18461, 18481, 18493, 18503, 18517, 18521, 18523, 18539, 18541, 18553, 18583, 18587, 18593, 18617, 18637, 18661, 18671, 18679, 18691, 18701, 18713, 18719, 18731, 18743, 18749, 18757, 18773, 18787, 18793],
    [18797, 18803, 18839, 18859, 18869, 18899, 18911, 18913, 18917, 18919, 18947, 18959, 18973, 18979, 19001, 19009, 19013, 19031, 19037, 19051, 19069, 19073, 19079, 19081, 19087, 19121, 19139, 19141, 19157, 19163, 19181, 19183],
    [19207, 19211, 19213, 19219, 19231, 19237, 19249, 19259, 19267, 19273, 19289, 19301, 19309, 19319, 19333, 19373, 19379, 19381, 19387, 19391, 19403, 19417, 19421, 19423, 19427, 19429, 19433, 19441, 19447, 19457, 19463, 19469],
    [19471, 19477, 19483, 19489, 19501, 19507, 19531, 19541, 19543, 19553, 19559, 19571, 19577, 19583, 19597, 19603, 19609, 19661, 19681, 19687, 19697, 19699, 19709, 19717, 19727, 19739, 19751, 19753, 19759, 19763, 19777, 19793],
    [19801, 19813, 19819, 19841, 19843, 19853, 19861, 19867, 19889, 19891, 19913, 19919, 19927, 19937, 19949, 19961, 19963, 19973, 19979, 19991, 19993, 19997, 20011, 20021, 20023, 20029, 20047, 20051, 20063, 20071, 20089, 20101],
    [20107, 20113, 20117, 20123, 20129, 20143, 20147, 20149, 20161, 20173, 20177, 20183, 20201, 20219, 20231, 20233, 20249, 20261, 20269, 20287, 20297, 20323, 20327, 20333, 20341, 20347, 20353, 20357, 20359, 20369, 20389, 20393],
    [20399, 20407, 20411, 20431, 20441, 20443, 20477, 20479, 20483, 20507, 20509, 20521, 20533, 20543, 20549, 20551, 20563, 20593, 20599, 20611, 20627, 20639, 20641, 20663, 20681, 20693, 20707, 20717, 20719, 20731, 20743, 20747],
    [20749, 20753, 20759, 20771, 20773, 20789, 20807, 20809, 20849, 20857, 20873, 20879, 20887, 20897, 20899, 20903, 20921, 20929, 20939, 20947, 20959, 20963, 20981, 20983, 21001, 21011, 21013, 21017, 21019, 21023, 21031, 21059],
    [21061, 21067, 21089, 21101, 21107, 21121, 21139, 21143, 21149, 21157, 21163, 21169, 21179, 21187, 21191, 21193, 21211, 21221, 21227, 21247, 21269, 21277, 21283, 21313, 21317, 21319, 21323, 21341, 21347, 21377, 21379, 21383],
    [21391, 21397, 21401, 21407, 21419, 21433, 21467, 21481, 21487, 21491, 21493, 21499, 21503, 21517, 21521, 21523, 21529, 21557, 21559, 21563, 21569, 21577, 21587, 21589, 21599, 21601, 21611, 21613, 21617, 21647, 21649, 21661],
    [21673, 21683, 21701, 21713, 21727, 21737, 21739, 21751, 21757, 21767, 21773, 21787, 21799, 21803, 21817, 21821, 21839, 21841, 21851, 21859, 21863, 21871, 21881, 21893, 21911, 21929, 21937, 21943, 21961, 21977, 21991, 21997],
    [22003, 22013, 22027, 22031, 22037, 22039, 22051, 22063, 22067, 22073, 22079, 22091, 22093, 22109, 22111, 22123, 22129, 22133, 22147, 22153, 22157, 22159, 22171, 22189, 22193, 22229, 22247, 22259, 22271, 22273, 22277, 22279],
    [22283, 22291, 22303, 22307, 22343, 22349, 22367, 22369, 22381, 22391, 22397, 22409, 22433, 22441, 22447, 22453, 22469, 22481, 22483, 22501, 22511, 22531, 22541, 22543, 22549, 22567, 22571, 22573, 22613, 22619, 22621, 22637],
    [22639, 22643, 22651, 22669, 22679, 22691, 22697, 22699, 22709, 22717, 22721, 22727, 22739, 22741, 22751, 22769, 22777, 22783, 22787, 22807, 22811, 22817, 22853, 22859, 22861, 22871, 22877, 22901, 22907, 22921, 22937, 22943],
    [22961, 22963, 22973, 22993, 23003, 23011, 23017, 23021, 23027, 23029, 23039, 23041, 23053, 23057, 23059, 23063, 23071, 23081, 23087, 23099, 23117, 23131, 23143, 23159, 23167, 23173, 23189, 23197, 23201, 23203, 23209, 23227],
    [23251, 23269, 23279, 23291, 23293, 23297, 23311, 23321, 23327, 23333, 23339, 23357, 23369, 23371, 23399, 23417, 23431, 23447, 23459, 23473, 23497, 23509, 23531, 23537, 23539, 23549, 23557, 23561, 23563, 23567, 23581, 23593],
    [23599, 23603, 23609, 23623, 23627, 23629, 23633, 23663, 23669, 23671, 23677, 23687, 23689, 23719, 23741, 23743, 23747, 23753, 23761, 23767, 23773, 23789, 23801, 23813, 23819, 23827, 23831, 23833, 23857, 23869, 23873, 23879],
    [23887, 23893, 23899, 23909, 23911, 23917, 23929, 23957, 23971, 23977, 23981, 23993, 24001, 24007, 24019, 24023, 24029, 24043, 24049, 24061, 24071, 24077, 24083, 24091, 24097, 24103, 24107, 24109, 24113, 24121, 24133, 24137],
    [24151, 24169, 24179, 24181, 24197, 24203, 24223, 24229, 24239, 24247, 24251, 24281, 24317, 24329, 24337, 24359, 24371, 24373, 24379, 24391, 24407, 24413, 24419, 24421, 24439, 24443, 24469, 24473, 24481, 24499, 24509, 24517],
    [24527, 24533, 24547, 24551, 24571, 24593, 24611, 24623, 24631, 24659, 24671, 24677, 24683, 24691, 24697, 24709, 24733, 24749, 24763, 24767, 24781, 24793, 24799, 24809, 24821, 24841, 24847, 24851, 24859, 24877, 24889, 24907],
    [24917, 24919, 24923, 24943, 24953, 24967, 24971, 24977, 24979, 24989, 25013, 25031, 25033, 25037, 25057, 25073, 25087, 25097, 25111, 25117, 25121, 25127, 25147, 25153, 25163, 25169, 25171, 25183, 25189, 25219, 25229, 25237],
    [25243, 25247, 25253, 25261, 25301, 25303, 25307, 25309, 25321, 25339, 25343, 25349, 25357, 25367, 25373, 25391, 25409, 25411, 25423, 25439, 25447, 25453, 25457, 25463, 25469, 25471, 25523, 25537, 25541, 25561, 25577, 25579],
    [25583, 25589, 25601, 25603, 25609, 25621, 25633, 25639, 25643, 25657, 25667, 25673, 25679, 25693, 25703, 25717, 25733, 25741, 25747, 25759, 25763, 25771, 25793, 25799, 25801, 25819, 25841, 25847, 25849, 25867, 25873, 25889],
    [25903, 25913, 25919, 25931, 25933, 25939, 25943, 25951, 25969, 25981, 25997, 25999, 26003, 26017, 26021, 26029, 26041, 26053, 26083, 26099, 26107, 26111, 26113, 26119, 26141, 26153, 26161, 26171, 26177, 26183, 26189, 26203],
    [26209, 26227, 26237, 26249, 26251, 26261, 26263, 26267, 26293, 26297, 26309, 26317, 26321, 26339, 26347, 26357, 26371, 26387, 26393, 26399, 26407, 26417, 26423, 26431, 26437, 26449, 26459, 26479, 26489, 26497, 26501, 26513],
    [26539, 26557, 26561, 26573, 26591, 26597, 26627, 26633, 26641, 26647, 26669, 26681, 26683, 26687, 26693, 26699, 26701, 26711, 26713, 26717, 26723, 26729, 26731, 26737, 26759, 26777, 26783, 26801, 26813, 26821, 26833, 26839],
    [26849, 26861, 26863, 26879, 26881, 26891, 26893, 26903, 26921, 26927, 26947, 26951, 26953, 26959, 26981, 26987, 26993, 27011, 27017, 27031, 27043, 27059, 27061, 27067, 27073, 27077, 27091, 27103, 27107, 27109, 27127, 27143],
    [27179, 27191, 27197, 27211, 27239, 27241, 27253, 27259, 27271, 27277, 27281, 27283, 27299, 27329, 27337, 27361, 27367, 27397, 27407, 27409, 27427, 27431, 27437, 27449, 27457]
  ]

private def getPrime (i : ℕ) : ℕ :=
  let r := i / 32
  let c := i % 32
  if r < 32 then (primeTbl0.getD r []).getD c 0
  else if r < 64 then (primeTbl1.getD (r - 32) []).getD c 0
  else (primeTbl2.getD (r - 64) []).getD c 0

private def allCompBetween (lo hi : ℕ) : Bool :=
  (List.range (hi - lo)).all fun j => !(isPrimeSmall (lo + j))

private theorem allCompBetween_spec (lo hi : ℕ) (h : allCompBetween lo hi = true) :
    ∀ x, lo ≤ x → x < hi → ¬ x.Prime := by
  intro x hlo hhi hxp
  simp only [allCompBetween, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at h
  have hx := h (x - lo) (by omega)
  rw [show lo + (x - lo) = x by omega] at hx
  have ht := (isPrimeSmall_iff x).mpr hxp
  rw [ht] at hx
  cases hx

private theorem count_eq_of_no_primes (lo hi : ℕ) (hle : lo ≤ hi)
    (hno : ∀ x, lo ≤ x → x < hi → ¬ x.Prime) :
    Nat.count Nat.Prime hi = Nat.count Nat.Prime lo := by
  induction hi, hle using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [Nat.count_succ, if_neg (hno k hk (Nat.lt_succ_self k)), Nat.add_zero]
    exact ih (fun x h1 h2 => hno x h1 (Nat.lt_succ_of_lt h2))

private def checkPrimesRow (r : ℕ) : Bool :=
  (List.range 32).all fun off =>
    if 3000 ≤ r * 32 + off then true
    else
      let lo := if r * 32 + off = 0 then 0 else getPrime (r * 32 + off - 1) + 1
      let p := getPrime (r * 32 + off)
      decide (lo ≤ p) && allCompBetween lo p && isPrimeSmall p

private def checkPrimesBlock (r0 len : ℕ) : Bool :=
  (List.range len).all fun dr => checkPrimesRow (r0 + dr)

private theorem checkPrimes_0 : checkPrimesBlock 0 8 = true := by decide +kernel
private theorem checkPrimes_1 : checkPrimesBlock 8 8 = true := by decide +kernel
private theorem checkPrimes_2 : checkPrimesBlock 16 8 = true := by decide +kernel
private theorem checkPrimes_3 : checkPrimesBlock 24 8 = true := by decide +kernel
private theorem checkPrimes_4 : checkPrimesBlock 32 8 = true := by decide +kernel
private theorem checkPrimes_5 : checkPrimesBlock 40 8 = true := by decide +kernel
private theorem checkPrimes_6 : checkPrimesBlock 48 8 = true := by decide +kernel
private theorem checkPrimes_7 : checkPrimesBlock 56 8 = true := by decide +kernel
private theorem checkPrimes_8 : checkPrimesBlock 64 8 = true := by decide +kernel
private theorem checkPrimes_9 : checkPrimesBlock 72 8 = true := by decide +kernel
private theorem checkPrimes_10 : checkPrimesBlock 80 8 = true := by decide +kernel
private theorem checkPrimes_11 : checkPrimesBlock 88 6 = true := by decide +kernel

private theorem checkPrimesRow_ok : ∀ r < 94, checkPrimesRow r = true := by
  intro r hr
  have hdisj : r < 8 ∨ (8 ≤ r ∧ r < 16) ∨ (16 ≤ r ∧ r < 24) ∨ (24 ≤ r ∧ r < 32) ∨ (32 ≤ r ∧ r < 40) ∨ (40 ≤ r ∧ r < 48) ∨ (48 ≤ r ∧ r < 56) ∨ (56 ≤ r ∧ r < 64) ∨ (64 ≤ r ∧ r < 72) ∨ (72 ≤ r ∧ r < 80) ∨ (80 ≤ r ∧ r < 88) ∨ 88 ≤ r := by omega
  rcases hdisj with h0 | ⟨hlo1, hhi1⟩ | ⟨hlo2, hhi2⟩ | ⟨hlo3, hhi3⟩ | ⟨hlo4, hhi4⟩ | ⟨hlo5, hhi5⟩ | ⟨hlo6, hhi6⟩ | ⟨hlo7, hhi7⟩ | ⟨hlo8, hhi8⟩ | ⟨hlo9, hhi9⟩ | ⟨hlo10, hhi10⟩ | h11
  · have hc := checkPrimes_0
    simp only [checkPrimesBlock, List.all_eq_true, List.mem_range] at hc
    simpa [show 0 + (r - 0) = r by omega] using hc (r - 0) (by omega)
  · have hc := checkPrimes_1
    simp only [checkPrimesBlock, List.all_eq_true, List.mem_range] at hc
    simpa [show 8 + (r - 8) = r by omega] using hc (r - 8) (by omega)
  · have hc := checkPrimes_2
    simp only [checkPrimesBlock, List.all_eq_true, List.mem_range] at hc
    simpa [show 16 + (r - 16) = r by omega] using hc (r - 16) (by omega)
  · have hc := checkPrimes_3
    simp only [checkPrimesBlock, List.all_eq_true, List.mem_range] at hc
    simpa [show 24 + (r - 24) = r by omega] using hc (r - 24) (by omega)
  · have hc := checkPrimes_4
    simp only [checkPrimesBlock, List.all_eq_true, List.mem_range] at hc
    simpa [show 32 + (r - 32) = r by omega] using hc (r - 32) (by omega)
  · have hc := checkPrimes_5
    simp only [checkPrimesBlock, List.all_eq_true, List.mem_range] at hc
    simpa [show 40 + (r - 40) = r by omega] using hc (r - 40) (by omega)
  · have hc := checkPrimes_6
    simp only [checkPrimesBlock, List.all_eq_true, List.mem_range] at hc
    simpa [show 48 + (r - 48) = r by omega] using hc (r - 48) (by omega)
  · have hc := checkPrimes_7
    simp only [checkPrimesBlock, List.all_eq_true, List.mem_range] at hc
    simpa [show 56 + (r - 56) = r by omega] using hc (r - 56) (by omega)
  · have hc := checkPrimes_8
    simp only [checkPrimesBlock, List.all_eq_true, List.mem_range] at hc
    simpa [show 64 + (r - 64) = r by omega] using hc (r - 64) (by omega)
  · have hc := checkPrimes_9
    simp only [checkPrimesBlock, List.all_eq_true, List.mem_range] at hc
    simpa [show 72 + (r - 72) = r by omega] using hc (r - 72) (by omega)
  · have hc := checkPrimes_10
    simp only [checkPrimesBlock, List.all_eq_true, List.mem_range] at hc
    simpa [show 80 + (r - 80) = r by omega] using hc (r - 80) (by omega)
  · have hc := checkPrimes_11
    simp only [checkPrimesBlock, List.all_eq_true, List.mem_range] at hc
    simpa [show 88 + (r - 88) = r by omega] using hc (r - 88) (by omega)

private theorem checkPrimes_spec :
    ∀ k < 3000, getPrime k = Nat.nth Nat.Prime k ∧ Nat.count Nat.Prime (getPrime k + 1) = k + 1 := by
  intro k
  induction k with
  | zero =>
    intro _
    have hrow := checkPrimesRow_ok 0 (by omega)
    simp only [checkPrimesRow, List.all_eq_true, List.mem_range] at hrow
    have hitem := hrow 0 (by omega)
    rw [if_neg (by omega), if_pos rfl] at hitem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hitem
    rcases hitem with ⟨⟨hle, hcomp⟩, hpBool⟩
    have hp : (getPrime 0).Prime := (isPrimeSmall_iff _).mp hpBool
    have hcnt : Nat.count Nat.Prime (getPrime 0) = 0 := by
      rw [count_eq_of_no_primes 0 (getPrime 0) hle (allCompBetween_spec 0 _ hcomp)]
      exact @Nat.count_zero Nat.Prime _
    have hnth : Nat.nth Nat.Prime 0 = getPrime 0 := by
      have := Nat.nth_count hp; rwa [hcnt] at this
    refine ⟨hnth.symm, ?_⟩
    rw [Nat.count_succ, if_pos hp, hcnt]
  | succ k ih =>
    intro hk
    have ihk := ih (by omega)
    have hrow := checkPrimesRow_ok ((k + 1) / 32) (by omega)
    simp only [checkPrimesRow, List.all_eq_true, List.mem_range] at hrow
    have hitem := hrow ((k + 1) % 32) (by omega)
    rw [show (k + 1) / 32 * 32 + (k + 1) % 32 = k + 1 by omega,
      if_neg (by omega : ¬ 3000 ≤ k + 1),
      if_neg (by omega : k + 1 ≠ 0), Nat.add_sub_cancel] at hitem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hitem
    rcases hitem with ⟨⟨hle, hcomp⟩, hpBool⟩
    have hp : (getPrime (k + 1)).Prime := (isPrimeSmall_iff _).mp hpBool
    have hcnt : Nat.count Nat.Prime (getPrime (k + 1)) = k + 1 := by
      rw [count_eq_of_no_primes (getPrime k + 1) (getPrime (k + 1)) hle (allCompBetween_spec _ _ hcomp), ihk.2]
    have hnth : Nat.nth Nat.Prime (k + 1) = getPrime (k + 1) := by
      have := Nat.nth_count hp; rwa [hcnt] at this
    refine ⟨hnth.symm, ?_⟩
    rw [Nat.count_succ, if_pos hp, hcnt]

private theorem prime_eq (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ 3000) : prime i = getPrime (i - 1) := by
  exact (checkPrimes_spec (i - 1) (by omega)).1.symm

private def checkWit (n p : ℕ) : Bool :=
  let pn := getPrime (n - 1)
  isPrimeSmall p && decide (p ≤ pn) && isPrimeBool (pn * p - 2)

private def checkBlk (start : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps => checkWit start p && checkBlk (start + 1) ps

private theorem checkBlk_sound (start : ℕ) (ps : List ℕ) (h : checkBlk start ps = true) :
    ∀ i (hi : i < ps.length), checkWit (start + i) ps[i] = true := by
  induction ps generalizing start with
  | nil => intro i hi; simp at hi
  | cons p rest ih =>
    intro i hi
    simp only [checkBlk, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ m =>
      have := ih (start + 1) h.2 m (by simp at hi; omega)
      rwa [Nat.add_assoc, Nat.add_comm 1 m] at this

private theorem checkWit_sound {n p : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 3000)
    (h : checkWit n p = true) : ∃ q : ℕ, q.Prime ∧ q ≤ prime n ∧ (prime n * q - 2).Prime := by
  simp only [checkWit, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hp1, hle⟩, hp2⟩ := h
  rw [prime_eq n hn1 hn2]
  exact ⟨p, (isPrimeSmall_iff p).mp hp1, hle, isPrimeBool_sound hp2⟩

private def wBlk_0 : List ℕ := [2, 3, 3, 3, 3, 3, 5, 7, 3, 11, 13, 3, 11, 3, 3, 3]
private theorem checkBlk_ok_0 : checkBlk 1 wBlk_0 = true := by decide +kernel
private def wBlk_1 : List ℕ := [5, 3, 3, 3, 7, 19, 11, 5, 7, 5, 3, 23, 7, 3, 3, 5]
private theorem checkBlk_ok_1 : checkBlk 17 wBlk_1 = true := by decide +kernel
private def wBlk_2 : List ℕ := [3, 7, 5, 31, 7, 3, 3, 5, 17, 3, 3, 3, 5, 19, 3, 7]
private theorem checkBlk_ok_2 : checkBlk 33 wBlk_2 = true := by decide +kernel
private def wBlk_3 : List ℕ := [29, 7, 5, 5, 61, 3, 3, 3, 11, 3, 3, 11, 7, 3, 3, 5]
private theorem checkBlk_ok_3 : checkBlk 49 wBlk_3 = true := by decide +kernel
private def wBlk_4 : List ℕ := [3, 5, 3, 3, 3, 7, 11, 11, 19, 3, 61, 5, 29, 7, 3, 7]
private theorem checkBlk_ok_4 : checkBlk 65 wBlk_4 = true := by decide +kernel
private def wBlk_5 : List ℕ := [17, 13, 3, 3, 61, 3, 5, 13, 3, 67, 3, 5, 3, 3, 7, 11]
private theorem checkBlk_ok_5 : checkBlk 81 wBlk_5 = true := by decide +kernel
private def wBlk_6 : List ℕ := [5, 23, 3, 3, 13, 3, 41, 5, 19, 13, 3, 3, 17, 3, 43, 7]
private theorem checkBlk_ok_6 : checkBlk 97 wBlk_6 = true := by decide +kernel
private def wBlk_7 : List ℕ := [5, 37, 19, 5, 37, 23, 23, 11, 109, 3, 3, 5, 19, 29, 19, 5]
private theorem checkBlk_ok_7 : checkBlk 113 wBlk_7 = true := by decide +kernel
private def wBlk_8 : List ℕ := [3, 31, 7, 11, 3, 3, 3, 7, 5, 7, 3, 17, 43, 11, 3, 5]
private theorem checkBlk_ok_8 : checkBlk 129 wBlk_8 = true := by decide +kernel
private def wBlk_9 : List ℕ := [7, 11, 3, 5, 7, 11, 13, 11, 3, 3, 3, 3, 109, 5, 37, 5]
private theorem checkBlk_ok_9 : checkBlk 145 wBlk_9 = true := by decide +kernel
private def wBlk_10 : List ℕ := [5, 3, 13, 53, 17, 47, 3, 7, 31, 3, 17, 3, 5, 7, 19, 107]
private theorem checkBlk_ok_10 : checkBlk 161 wBlk_10 = true := by decide +kernel
private def wBlk_11 : List ℕ := [31, 3, 3, 7, 3, 3, 7, 5, 3, 11, 7, 37, 7, 11, 3, 5]
private theorem checkBlk_ok_11 : checkBlk 177 wBlk_11 = true := by decide +kernel
private def wBlk_12 : List ℕ := [3, 3, 3, 11, 19, 3, 29, 5, 5, 3, 3, 7, 17, 47, 7, 3]
private theorem checkBlk_ok_12 : checkBlk 193 wBlk_12 = true := by decide +kernel
private def wBlk_13 : List ℕ := [11, 19, 3, 23, 3, 3, 47, 19, 43, 5, 3, 5, 19, 7, 5, 31]
private theorem checkBlk_ok_13 : checkBlk 209 wBlk_13 = true := by decide +kernel
private def wBlk_14 : List ℕ := [29, 157, 3, 5, 3, 5, 3, 7, 13, 3, 3, 5, 19, 11, 11, 11]
private theorem checkBlk_ok_14 : checkBlk 225 wBlk_14 = true := by decide +kernel
private def wBlk_15 : List ℕ := [3, 3, 7, 19, 3, 5, 13, 5, 31, 41, 3, 3, 29, 7, 23, 5]
private theorem checkBlk_ok_15 : checkBlk 241 wBlk_15 = true := by decide +kernel
private def wBlk_16 : List ℕ := [3, 13, 3, 3, 3, 3, 7, 3, 29, 31, 5, 23, 3, 3, 43, 7]
private theorem checkBlk_ok_16 : checkBlk 257 wBlk_16 = true := by decide +kernel
private def wBlk_17 : List ℕ := [7, 67, 7, 3, 5, 31, 19, 3, 11, 13, 17, 3, 43, 83, 7, 17]
private theorem checkBlk_ok_17 : checkBlk 273 wBlk_17 = true := by decide +kernel
private def wBlk_18 : List ℕ := [7, 29, 3, 5, 3, 3, 13, 5, 3, 11, 11, 7, 31, 83, 31, 3]
private theorem checkBlk_ok_18 : checkBlk 289 wBlk_18 = true := by decide +kernel
private def wBlk_19 : List ℕ := [13, 19, 3, 31, 5, 7, 5, 5, 53, 3, 5, 7, 11, 83, 3, 11]
private theorem checkBlk_ok_19 : checkBlk 305 wBlk_19 = true := by decide +kernel
private def wBlk_20 : List ℕ := [13, 7, 3, 3, 17, 3, 19, 3, 3, 3, 3, 3, 7, 5, 19, 83]
private theorem checkBlk_ok_20 : checkBlk 321 wBlk_20 = true := by decide +kernel
private def wBlk_21 : List ℕ := [7, 17, 3, 7, 31, 5, 17, 43, 3, 17, 13, 3, 53, 3, 61, 3]
private theorem checkBlk_ok_21 : checkBlk 337 wBlk_21 = true := by decide +kernel
private def wBlk_22 : List ℕ := [5, 13, 19, 3, 11, 41, 23, 5, 3, 3, 17, 17, 13, 3, 59, 3]
private theorem checkBlk_ok_22 : checkBlk 353 wBlk_22 = true := by decide +kernel
private def wBlk_23 : List ℕ := [3, 3, 19, 5, 5, 13, 3, 5, 5, 7, 5, 13, 5, 5, 19, 83]
private theorem checkBlk_ok_23 : checkBlk 369 wBlk_23 = true := by decide +kernel
private def wBlk_24 : List ℕ := [67, 5, 3, 67, 13, 3, 31, 5, 47, 7, 5, 13, 7, 29, 3, 3]
private theorem checkBlk_ok_24 : checkBlk 385 wBlk_24 = true := by decide +kernel
private def wBlk_25 : List ℕ := [67, 5, 13, 3, 11, 43, 3, 11, 151, 29, 73, 47, 3, 13, 7, 3]
private theorem checkBlk_ok_25 : checkBlk 401 wBlk_25 = true := by decide +kernel
private def wBlk_26 : List ℕ := [11, 13, 3, 3, 5, 37, 3, 11, 31, 5, 3, 5, 103, 11, 3, 5]
private theorem checkBlk_ok_26 : checkBlk 417 wBlk_26 = true := by decide +kernel
private def wBlk_27 : List ℕ := [61, 3, 3, 23, 7, 3, 3, 37, 5, 5, 19, 41, 31, 5, 13, 29]
private theorem checkBlk_ok_27 : checkBlk 433 wBlk_27 = true := by decide +kernel
private def wBlk_28 : List ℕ := [19, 13, 7, 11, 17, 29, 3, 3, 97, 5, 7, 3, 7, 3, 5, 3]
private theorem checkBlk_ok_28 : checkBlk 449 wBlk_28 = true := by decide +kernel
private def wBlk_29 : List ℕ := [13, 7, 19, 3, 17, 73, 7, 3, 11, 13, 3, 7, 5, 79, 5, 23]
private theorem checkBlk_ok_29 : checkBlk 465 wBlk_29 = true := by decide +kernel
private def wBlk_30 : List ℕ := [7, 17, 3, 11, 7, 3, 7, 53, 37, 3, 19, 17, 19, 3, 17, 73]
private theorem checkBlk_ok_30 : checkBlk 481 wBlk_30 = true := by decide +kernel
private def wBlk_31 : List ℕ := [3, 5, 19, 3, 5, 43, 11, 7, 3, 17, 3, 3, 3, 37, 17, 5]
private theorem checkBlk_ok_31 : checkBlk 497 wBlk_31 = true := by decide +kernel
private def wBlk_32 : List ℕ := [37, 17, 3, 19, 5, 127, 5, 13, 3, 7, 5, 3, 97, 29, 13, 167]
private theorem checkBlk_ok_32 : checkBlk 513 wBlk_32 = true := by decide +kernel
private def wBlk_33 : List ℕ := [5, 23, 3, 3, 7, 3, 13, 3, 127, 5, 31, 3, 3, 5, 7, 11]
private theorem checkBlk_ok_33 : checkBlk 529 wBlk_33 = true := by decide +kernel
private def wBlk_34 : List ℕ := [17, 19, 3, 3, 7, 29, 29, 3, 29, 3, 11, 61, 19, 11, 79, 19]
private theorem checkBlk_ok_34 : checkBlk 545 wBlk_34 = true := by decide +kernel
private def wBlk_35 : List ℕ := [17, 5, 41, 3, 61, 13, 3, 7, 5, 5, 3, 17, 67, 67, 3, 23]
private theorem checkBlk_ok_35 : checkBlk 561 wBlk_35 = true := by decide +kernel
private def wBlk_36 : List ℕ := [23, 7, 5, 13, 3, 73, 3, 41, 3, 89, 13, 11, 17, 3, 3, 3]
private theorem checkBlk_ok_36 : checkBlk 577 wBlk_36 = true := by decide +kernel
private def wBlk_37 : List ℕ := [31, 11, 7, 7, 5, 3, 17, 11, 23, 3, 13, 3, 41, 5, 17, 3]
private theorem checkBlk_ok_37 : checkBlk 593 wBlk_37 = true := by decide +kernel
private def wBlk_38 : List ℕ := [7, 3, 7, 3, 23, 61, 3, 23, 67, 3, 13, 11, 31, 3, 3, 19]
private theorem checkBlk_ok_38 : checkBlk 609 wBlk_38 = true := by decide +kernel
private def wBlk_39 : List ℕ := [23, 31, 11, 11, 79, 13, 13, 47, 41, 3, 3, 5, 37, 19, 3, 3]
private theorem checkBlk_ok_39 : checkBlk 625 wBlk_39 = true := by decide +kernel
private def wBlk_40 : List ℕ := [7, 3, 29, 7, 11, 5, 3, 3, 3, 13, 19, 23, 3, 5, 7, 7]
private theorem checkBlk_ok_40 : checkBlk 641 wBlk_40 = true := by decide +kernel
private def wBlk_41 : List ℕ := [5, 83, 3, 5, 3, 3, 3, 17, 7, 23, 37, 7, 61, 5, 29, 3]
private theorem checkBlk_ok_41 : checkBlk 657 wBlk_41 = true := by decide +kernel
private def wBlk_42 : List ℕ := [3, 7, 17, 5, 37, 7, 3, 3, 11, 31, 3, 13, 7, 3, 5, 13]
private theorem checkBlk_ok_42 : checkBlk 673 wBlk_42 = true := by decide +kernel
private def wBlk_43 : List ℕ := [3, 7, 5, 13, 109, 3, 5, 7, 5, 23, 3, 5, 43, 3, 3, 41]
private theorem checkBlk_ok_43 : checkBlk 689 wBlk_43 = true := by decide +kernel
private def wBlk_44 : List ℕ := [13, 11, 37, 41, 3, 17, 47, 5, 7, 7, 3, 31, 139, 37, 23, 31]
private theorem checkBlk_ok_44 : checkBlk 705 wBlk_44 = true := by decide +kernel
private def wBlk_45 : List ℕ := [19, 3, 107, 7, 3, 11, 13, 3, 29, 3, 13, 5, 37, 61, 37, 83]
private theorem checkBlk_ok_45 : checkBlk 721 wBlk_45 = true := by decide +kernel
private def wBlk_46 : List ℕ := [3, 5, 7, 41, 3, 43, 23, 7, 5, 37, 101, 3, 7, 3, 61, 11]
private theorem checkBlk_ok_46 : checkBlk 737 wBlk_46 = true := by decide +kernel
private def wBlk_47 : List ℕ := [17, 3, 5, 43, 7, 37, 11, 31, 3, 3, 5, 19, 7, 19, 11, 5]
private theorem checkBlk_ok_47 : checkBlk 753 wBlk_47 = true := by decide +kernel
private def wBlk_48 : List ℕ := [3, 3, 3, 3, 7, 11, 31, 5, 3, 31, 5, 11, 7, 11, 3, 43]
private theorem checkBlk_ok_48 : checkBlk 769 wBlk_48 = true := by decide +kernel
private def wBlk_49 : List ℕ := [23, 137, 7, 3, 17, 47, 3, 3, 19, 11, 13, 3, 17, 43, 29, 3]
private theorem checkBlk_ok_49 : checkBlk 785 wBlk_49 = true := by decide +kernel
private def wBlk_50 : List ℕ := [3, 3, 43, 3, 5, 7, 5, 31, 7, 3, 37, 19, 17, 3, 47, 43]
private theorem checkBlk_ok_50 : checkBlk 801 wBlk_50 = true := by decide +kernel
private def wBlk_51 : List ℕ := [67, 3, 59, 31, 101, 5, 53, 5, 3, 13, 17, 5, 3, 37, 13, 7]
private theorem checkBlk_ok_51 : checkBlk 817 wBlk_51 = true := by decide +kernel
private def wBlk_52 : List ℕ := [59, 7, 13, 7, 11, 283, 7, 3, 3, 3, 5, 61, 7, 29, 7, 3]
private theorem checkBlk_ok_52 : checkBlk 833 wBlk_52 = true := by decide +kernel
private def wBlk_53 : List ℕ := [5, 19, 43, 59, 5, 3, 31, 7, 11, 47, 31, 37, 7, 29, 3, 3]
private theorem checkBlk_ok_53 : checkBlk 849 wBlk_53 = true := by decide +kernel
private def wBlk_54 : List ℕ := [3, 37, 11, 7, 47, 23, 3, 5, 3, 11, 97, 3, 37, 3, 19, 11]
private theorem checkBlk_ok_54 : checkBlk 865 wBlk_54 = true := by decide +kernel
private def wBlk_55 : List ℕ := [3, 5, 5, 11, 3, 7, 17, 3, 3, 3, 23, 31, 29, 19, 3, 11]
private theorem checkBlk_ok_55 : checkBlk 881 wBlk_55 = true := by decide +kernel
private def wBlk_56 : List ℕ := [3, 3, 31, 37, 3, 11, 17, 157, 37, 11, 3, 7, 5, 17, 5, 5]
private theorem checkBlk_ok_56 : checkBlk 897 wBlk_56 = true := by decide +kernel
private def wBlk_57 : List ℕ := [3, 19, 5, 7, 3, 3, 3, 43, 11, 61, 67, 17, 13, 3, 3, 3]
private theorem checkBlk_ok_57 : checkBlk 913 wBlk_57 = true := by decide +kernel
private def wBlk_58 : List ℕ := [11, 19, 53, 19, 3, 3, 3, 29, 3, 7, 7, 31, 13, 11, 5, 3]
private theorem checkBlk_ok_58 : checkBlk 929 wBlk_58 = true := by decide +kernel
private def wBlk_59 : List ℕ := [19, 19, 3, 17, 97, 5, 37, 3, 3, 5, 7, 3, 3, 37, 71, 73]
private theorem checkBlk_ok_59 : checkBlk 945 wBlk_59 = true := by decide +kernel
private def wBlk_60 : List ℕ := [3, 29, 23, 11, 109, 3, 23, 3, 19, 83, 11, 7, 3, 3, 3, 3]
private theorem checkBlk_ok_60 : checkBlk 961 wBlk_60 = true := by decide +kernel
private def wBlk_61 : List ℕ := [7, 11, 79, 3, 17, 181, 7, 3, 7, 7, 41, 17, 5, 11, 11, 3]
private theorem checkBlk_ok_61 : checkBlk 977 wBlk_61 = true := by decide +kernel
private def wBlk_62 : List ℕ := [3, 7, 3, 31, 11, 5, 3, 11, 7, 7, 23, 17, 79, 3, 3, 29]
private theorem checkBlk_ok_62 : checkBlk 993 wBlk_62 = true := by decide +kernel
private def wBlk_63 : List ℕ := [103, 3, 5, 7, 31, 5, 41, 5, 19, 11, 181, 23, 5, 41, 3, 3]
private theorem checkBlk_ok_63 : checkBlk 1009 wBlk_63 = true := by decide +kernel
private def wBlk_64 : List ℕ := [3, 5, 7, 3, 37, 11, 13, 3, 3, 3, 5, 7, 7, 17, 3, 5]
private theorem checkBlk_ok_64 : checkBlk 1025 wBlk_64 = true := by decide +kernel
private def wBlk_65 : List ℕ := [3, 3, 13, 7, 31, 3, 3, 5, 19, 47, 19, 31, 23, 11, 61, 43]
private theorem checkBlk_ok_65 : checkBlk 1041 wBlk_65 = true := by decide +kernel
private def wBlk_66 : List ℕ := [3, 19, 13, 29, 3, 3, 3, 3, 7, 11, 13, 3, 3, 29, 37, 29]
private theorem checkBlk_ok_66 : checkBlk 1057 wBlk_66 = true := by decide +kernel
private def wBlk_67 : List ℕ := [3, 5, 31, 13, 3, 5, 41, 3, 3, 7, 11, 17, 3, 67, 7, 13]
private theorem checkBlk_ok_67 : checkBlk 1073 wBlk_67 = true := by decide +kernel
private def wBlk_68 : List ℕ := [3, 11, 29, 11, 13, 19, 3, 3, 17, 11, 13, 41, 23, 7, 17, 29]
private theorem checkBlk_ok_68 : checkBlk 1089 wBlk_68 = true := by decide +kernel
private def wBlk_69 : List ℕ := [7, 29, 7, 127, 7, 7, 71, 3, 5, 53, 5, 19, 17, 31, 19, 3]
private theorem checkBlk_ok_69 : checkBlk 1105 wBlk_69 = true := by decide +kernel
private def wBlk_70 : List ℕ := [13, 11, 23, 3, 19, 5, 7, 3, 7, 7, 37, 3, 3, 19, 13, 3]
private theorem checkBlk_ok_70 : checkBlk 1121 wBlk_70 = true := by decide +kernel
private def wBlk_71 : List ℕ := [5, 3, 13, 139, 47, 131, 5, 5, 11, 31, 23, 7, 23, 3, 23, 41]
private theorem checkBlk_ok_71 : checkBlk 1137 wBlk_71 = true := by decide +kernel
private def wBlk_72 : List ℕ := [37, 3, 7, 5, 3, 127, 3, 17, 13, 7, 31, 17, 5, 13, 23, 3]
private theorem checkBlk_ok_72 : checkBlk 1153 wBlk_72 = true := by decide +kernel
private def wBlk_73 : List ℕ := [3, 7, 5, 3, 23, 5, 17, 11, 53, 43, 11, 3, 29, 37, 29, 3]
private theorem checkBlk_ok_73 : checkBlk 1169 wBlk_73 = true := by decide +kernel
private def wBlk_74 : List ℕ := [19, 3, 31, 3, 41, 13, 3, 19, 13, 5, 7, 29, 19, 5, 31, 61]
private theorem checkBlk_ok_74 : checkBlk 1185 wBlk_74 = true := by decide +kernel
private def wBlk_75 : List ℕ := [7, 11, 137, 47, 31, 79, 7, 5, 83, 13, 43, 109, 11, 5, 5, 3]
private theorem checkBlk_ok_75 : checkBlk 1201 wBlk_75 = true := by decide +kernel
private def wBlk_76 : List ℕ := [7, 3, 13, 5, 103, 73, 5, 29, 19, 41, 37, 7, 3, 5, 7, 3]
private theorem checkBlk_ok_76 : checkBlk 1217 wBlk_76 = true := by decide +kernel
private def wBlk_77 : List ℕ := [7, 3, 5, 7, 17, 3, 73, 37, 3, 13, 17, 29, 19, 5, 31, 11]
private theorem checkBlk_ok_77 : checkBlk 1233 wBlk_77 = true := by decide +kernel
private def wBlk_78 : List ℕ := [11, 3, 23, 3, 3, 41, 3, 17, 3, 29, 7, 11, 3, 11, 5, 31]
private theorem checkBlk_ok_78 : checkBlk 1249 wBlk_78 = true := by decide +kernel
private def wBlk_79 : List ℕ := [3, 13, 59, 13, 5, 5, 3, 19, 11, 79, 17, 127, 5, 3, 23, 19]
private theorem checkBlk_ok_79 : checkBlk 1265 wBlk_79 = true := by decide +kernel
private def wBlk_80 : List ℕ := [3, 67, 5, 17, 13, 7, 29, 19, 29, 3, 29, 7, 5, 17, 11, 19]
private theorem checkBlk_ok_80 : checkBlk 1281 wBlk_80 = true := by decide +kernel
private def wBlk_81 : List ℕ := [3, 7, 13, 7, 13, 23, 3, 5, 11, 13, 13, 37, 11, 5, 3, 61]
private theorem checkBlk_ok_81 : checkBlk 1297 wBlk_81 = true := by decide +kernel
private def wBlk_82 : List ℕ := [3, 7, 5, 3, 43, 149, 41, 5, 31, 13, 3, 5, 109, 3, 19, 29]
private theorem checkBlk_ok_82 : checkBlk 1313 wBlk_82 = true := by decide +kernel
private def wBlk_83 : List ℕ := [31, 41, 3, 3, 11, 7, 7, 17, 53, 13, 59, 67, 5, 3, 3, 83]
private theorem checkBlk_ok_83 : checkBlk 1329 wBlk_83 = true := by decide +kernel
private def wBlk_84 : List ℕ := [11, 43, 3, 139, 3, 7, 5, 13, 23, 31, 3, 3, 3, 19, 47, 3]
private theorem checkBlk_ok_84 : checkBlk 1345 wBlk_84 = true := by decide +kernel
private def wBlk_85 : List ℕ := [3, 23, 11, 5, 19, 61, 3, 67, 3, 7, 23, 3, 5, 3, 5, 5]
private theorem checkBlk_ok_85 : checkBlk 1361 wBlk_85 = true := by decide +kernel
private def wBlk_86 : List ℕ := [3, 3, 43, 3, 83, 13, 53, 5, 17, 3, 13, 31, 5, 7, 11, 3]
private theorem checkBlk_ok_86 : checkBlk 1377 wBlk_86 = true := by decide +kernel
private def wBlk_87 : List ℕ := [41, 3, 13, 17, 3, 59, 3, 53, 7, 5, 31, 107, 13, 3, 7, 13]
private theorem checkBlk_ok_87 : checkBlk 1393 wBlk_87 = true := by decide +kernel
private def wBlk_88 : List ℕ := [3, 47, 31, 5, 5, 3, 3, 3, 3, 7, 3, 37, 31, 31, 5, 7]
private theorem checkBlk_ok_88 : checkBlk 1409 wBlk_88 = true := by decide +kernel
private def wBlk_89 : List ℕ := [23, 5, 101, 7, 17, 3, 5, 13, 13, 19, 29, 3, 41, 23, 7, 23]
private theorem checkBlk_ok_89 : checkBlk 1425 wBlk_89 = true := by decide +kernel
private def wBlk_90 : List ℕ := [3, 29, 7, 19, 5, 3, 13, 11, 3, 7, 11, 17, 11, 47, 3, 11]
private theorem checkBlk_ok_90 : checkBlk 1441 wBlk_90 = true := by decide +kernel
private def wBlk_91 : List ℕ := [31, 29, 3, 19, 29, 47, 3, 5, 13, 3, 5, 37, 5, 19, 3, 5]
private theorem checkBlk_ok_91 : checkBlk 1457 wBlk_91 = true := by decide +kernel
private def wBlk_92 : List ℕ := [5, 7, 3, 3, 17, 19, 3, 3, 7, 11, 13, 13, 3, 43, 3, 11]
private theorem checkBlk_ok_92 : checkBlk 1473 wBlk_92 = true := by decide +kernel
private def wBlk_93 : List ℕ := [17, 7, 11, 3, 3, 13, 3, 3, 11, 43, 13, 3, 29, 7, 3, 67]
private theorem checkBlk_ok_93 : checkBlk 1489 wBlk_93 = true := by decide +kernel
private def wBlk_94 : List ℕ := [13, 3, 7, 79, 13, 53, 23, 3, 71, 3, 5, 13, 7, 17, 103, 139]
private theorem checkBlk_ok_94 : checkBlk 1505 wBlk_94 = true := by decide +kernel
private def wBlk_95 : List ℕ := [11, 79, 3, 13, 3, 7, 11, 3, 7, 31, 13, 3, 19, 3, 17, 37]
private theorem checkBlk_ok_95 : checkBlk 1521 wBlk_95 = true := by decide +kernel
private def wBlk_96 : List ℕ := [5, 3, 37, 3, 3, 5, 5, 19, 3, 19, 11, 5, 7, 3, 61, 3]
private theorem checkBlk_ok_96 : checkBlk 1537 wBlk_96 = true := by decide +kernel
private def wBlk_97 : List ℕ := [5, 5, 11, 13, 13, 7, 41, 5, 53, 5, 3, 3, 7, 11, 3, 7]
private theorem checkBlk_ok_97 : checkBlk 1553 wBlk_97 = true := by decide +kernel
private def wBlk_98 : List ℕ := [37, 17, 5, 19, 11, 23, 31, 5, 3, 31, 7, 19, 3, 3, 5, 3]
private theorem checkBlk_ok_98 : checkBlk 1569 wBlk_98 = true := by decide +kernel
private def wBlk_99 : List ℕ := [7, 3, 31, 3, 61, 3, 37, 5, 61, 3, 113, 3, 5, 3, 3, 5]
private theorem checkBlk_ok_99 : checkBlk 1585 wBlk_99 = true := by decide +kernel
private def wBlk_100 : List ℕ := [37, 23, 3, 5, 3, 5, 3, 7, 17, 59, 3, 3, 59, 79, 41, 19]
private theorem checkBlk_ok_100 : checkBlk 1601 wBlk_100 = true := by decide +kernel
private def wBlk_101 : List ℕ := [13, 29, 3, 5, 5, 3, 3, 7, 19, 23, 3, 31, 5, 3, 31, 5]
private theorem checkBlk_ok_101 : checkBlk 1617 wBlk_101 = true := by decide +kernel
private def wBlk_102 : List ℕ := [19, 5, 3, 3, 17, 3, 5, 7, 3, 11, 43, 3, 3, 3, 5, 37]
private theorem checkBlk_ok_102 : checkBlk 1633 wBlk_102 = true := by decide +kernel
private def wBlk_103 : List ℕ := [3, 5, 59, 31, 11, 13, 19, 5, 41, 3, 13, 29, 31, 89, 13, 7]
private theorem checkBlk_ok_103 : checkBlk 1649 wBlk_103 = true := by decide +kernel
private def wBlk_104 : List ℕ := [7, 3, 5, 43, 53, 3, 17, 31, 3, 47, 3, 3, 7, 17, 3, 3]
private theorem checkBlk_ok_104 : checkBlk 1665 wBlk_104 = true := by decide +kernel
private def wBlk_105 : List ℕ := [3, 19, 37, 5, 3, 37, 3, 7, 5, 7, 41, 3, 19, 29, 7, 43]
private theorem checkBlk_ok_105 : checkBlk 1681 wBlk_105 = true := by decide +kernel
private def wBlk_106 : List ℕ := [61, 41, 31, 11, 3, 3, 3, 41, 3, 3, 11, 7, 5, 3, 11, 5]
private theorem checkBlk_ok_106 : checkBlk 1697 wBlk_106 = true := by decide +kernel
private def wBlk_107 : List ℕ := [37, 47, 17, 73, 3, 47, 31, 17, 127, 5, 5, 109, 13, 3, 53, 3]
private theorem checkBlk_ok_107 : checkBlk 1713 wBlk_107 = true := by decide +kernel
private def wBlk_108 : List ℕ := [41, 13, 41, 7, 11, 3, 41, 79, 7, 3, 197, 19, 17, 31, 107, 7]
private theorem checkBlk_ok_108 : checkBlk 1729 wBlk_108 = true := by decide +kernel
private def wBlk_109 : List ℕ := [5, 17, 7, 79, 29, 3, 3, 59, 5, 7, 73, 5, 13, 23, 3, 7]
private theorem checkBlk_ok_109 : checkBlk 1745 wBlk_109 = true := by decide +kernel
private def wBlk_110 : List ℕ := [17, 3, 13, 5, 3, 3, 5, 5, 7, 5, 3, 41, 7, 7, 7, 67]
private theorem checkBlk_ok_110 : checkBlk 1761 wBlk_110 = true := by decide +kernel
private def wBlk_111 : List ℕ := [23, 3, 19, 31, 11, 5, 43, 7, 23, 7, 5, 43, 157, 67, 11, 19]
private theorem checkBlk_ok_111 : checkBlk 1777 wBlk_111 = true := by decide +kernel
private def wBlk_112 : List ℕ := [7, 17, 19, 7, 5, 3, 3, 5, 3, 3, 19, 3, 3, 3, 3, 53]
private theorem checkBlk_ok_112 : checkBlk 1793 wBlk_112 = true := by decide +kernel
private def wBlk_113 : List ℕ := [3, 3, 31, 17, 13, 23, 67, 29, 41, 3, 31, 3, 7, 11, 5, 37]
private theorem checkBlk_ok_113 : checkBlk 1809 wBlk_113 = true := by decide +kernel
private def wBlk_114 : List ℕ := [5, 7, 13, 13, 53, 7, 71, 43, 5, 7, 47, 61, 239, 5, 29, 3]
private theorem checkBlk_ok_114 : checkBlk 1825 wBlk_114 = true := by decide +kernel
private def wBlk_115 : List ℕ := [19, 11, 3, 3, 5, 13, 43, 19, 3, 53, 3, 37, 3, 7, 3, 7]
private theorem checkBlk_ok_115 : checkBlk 1841 wBlk_115 = true := by decide +kernel
private def wBlk_116 : List ℕ := [5, 3, 107, 3, 3, 19, 23, 29, 61, 7, 53, 3, 23, 7, 5, 3]
private theorem checkBlk_ok_116 : checkBlk 1857 wBlk_116 = true := by decide +kernel
private def wBlk_117 : List ℕ := [3, 107, 5, 13, 23, 17, 31, 7, 5, 19, 5, 3, 23, 41, 31, 31]
private theorem checkBlk_ok_117 : checkBlk 1873 wBlk_117 = true := by decide +kernel
private def wBlk_118 : List ℕ := [3, 3, 3, 59, 17, 7, 7, 29, 3, 163, 19, 19, 19, 109, 3, 3]
private theorem checkBlk_ok_118 : checkBlk 1889 wBlk_118 = true := by decide +kernel
private def wBlk_119 : List ℕ := [3, 3, 11, 13, 3, 29, 3, 3, 7, 41, 3, 5, 3, 19, 7, 3]
private theorem checkBlk_ok_119 : checkBlk 1905 wBlk_119 = true := by decide +kernel
private def wBlk_120 : List ℕ := [89, 5, 3, 31, 5, 31, 37, 29, 41, 23, 3, 19, 17, 7, 3, 19]
private theorem checkBlk_ok_120 : checkBlk 1921 wBlk_120 = true := by decide +kernel
private def wBlk_121 : List ℕ := [19, 3, 3, 5, 11, 5, 139, 3, 29, 19, 3, 5, 5, 3, 13, 19]
private theorem checkBlk_ok_121 : checkBlk 1937 wBlk_121 = true := by decide +kernel
private def wBlk_122 : List ℕ := [5, 29, 5, 7, 29, 139, 7, 13, 3, 3, 5, 19, 11, 43, 37, 3]
private theorem checkBlk_ok_122 : checkBlk 1953 wBlk_122 = true := by decide +kernel
private def wBlk_123 : List ℕ := [3, 11, 47, 7, 3, 11, 13, 5, 7, 11, 41, 13, 3, 17, 37, 3]
private theorem checkBlk_ok_123 : checkBlk 1969 wBlk_123 = true := by decide +kernel
private def wBlk_124 : List ℕ := [7, 3, 3, 37, 31, 3, 11, 47, 17, 3, 3, 31, 7, 3, 23, 7]
private theorem checkBlk_ok_124 : checkBlk 1985 wBlk_124 = true := by decide +kernel
private def wBlk_125 : List ℕ := [3, 3, 3, 7, 3, 7, 37, 7, 53, 5, 23, 5, 31, 3, 7, 131]
private theorem checkBlk_ok_125 : checkBlk 2001 wBlk_125 = true := by decide +kernel
private def wBlk_126 : List ℕ := [31, 73, 109, 11, 11, 61, 17, 7, 71, 223, 3, 47, 19, 47, 23, 3]
private theorem checkBlk_ok_126 : checkBlk 2017 wBlk_126 = true := by decide +kernel
private def wBlk_127 : List ℕ := [13, 7, 5, 37, 3, 79, 3, 23, 11, 19, 3, 3, 53, 127, 3, 13]
private theorem checkBlk_ok_127 : checkBlk 2033 wBlk_127 = true := by decide +kernel
private def wBlk_128 : List ℕ := [13, 11, 5, 29, 3, 5, 37, 19, 17, 5, 7, 13, 73, 29, 3, 7]
private theorem checkBlk_ok_128 : checkBlk 2049 wBlk_128 = true := by decide +kernel
private def wBlk_129 : List ℕ := [3, 3, 97, 3, 7, 11, 3, 29, 11, 73, 71, 3, 79, 53, 37, 197]
private theorem checkBlk_ok_129 : checkBlk 2065 wBlk_129 = true := by decide +kernel
private def wBlk_130 : List ℕ := [11, 37, 3, 23, 79, 3, 43, 3, 7, 5, 3, 13, 5, 17, 5, 7]
private theorem checkBlk_ok_130 : checkBlk 2081 wBlk_130 = true := by decide +kernel
private def wBlk_131 : List ℕ := [13, 3, 29, 7, 179, 3, 3, 67, 29, 19, 193, 3, 23, 7, 331, 127]
private theorem checkBlk_ok_131 : checkBlk 2097 wBlk_131 = true := by decide +kernel
private def wBlk_132 : List ℕ := [23, 3, 7, 3, 3, 7, 11, 13, 41, 13, 5, 3, 97, 7, 17, 11]
private theorem checkBlk_ok_132 : checkBlk 2113 wBlk_132 = true := by decide +kernel
private def wBlk_133 : List ℕ := [3, 7, 13, 23, 37, 19, 3, 5, 101, 11, 17, 11, 3, 11, 3, 3]
private theorem checkBlk_ok_133 : checkBlk 2129 wBlk_133 = true := by decide +kernel
private def wBlk_134 : List ℕ := [5, 47, 11, 31, 5, 29, 3, 3, 5, 37, 17, 5, 103, 7, 5, 37]
private theorem checkBlk_ok_134 : checkBlk 2145 wBlk_134 = true := by decide +kernel
private def wBlk_135 : List ℕ := [3, 5, 23, 19, 7, 11, 5, 3, 3, 5, 11, 19, 5, 3, 41, 13]
private theorem checkBlk_ok_135 : checkBlk 2161 wBlk_135 = true := by decide +kernel
private def wBlk_136 : List ℕ := [97, 5, 3, 19, 31, 3, 7, 5, 7, 7, 5, 3, 19, 11, 7, 71]
private theorem checkBlk_ok_136 : checkBlk 2177 wBlk_136 = true := by decide +kernel
private def wBlk_137 : List ℕ := [5, 241, 13, 3, 3, 13, 5, 31, 23, 31, 17, 3, 19, 3, 11, 41]
private theorem checkBlk_ok_137 : checkBlk 2193 wBlk_137 = true := by decide +kernel
private def wBlk_138 : List ℕ := [3, 7, 7, 7, 31, 7, 13, 23, 37, 3, 29, 3, 5, 47, 3, 7]
private theorem checkBlk_ok_138 : checkBlk 2209 wBlk_138 = true := by decide +kernel
private def wBlk_139 : List ℕ := [37, 23, 13, 37, 23, 31, 5, 3, 47, 41, 29, 31, 7, 23, 13, 3]
private theorem checkBlk_ok_139 : checkBlk 2225 wBlk_139 = true := by decide +kernel
private def wBlk_140 : List ℕ := [31, 43, 7, 11, 7, 3, 3, 7, 149, 3, 5, 59, 3, 3, 11, 41]
private theorem checkBlk_ok_140 : checkBlk 2241 wBlk_140 = true := by decide +kernel
private def wBlk_141 : List ℕ := [3, 17, 11, 3, 13, 23, 19, 5, 7, 37, 3, 11, 5, 13, 109, 19]
private theorem checkBlk_ok_141 : checkBlk 2257 wBlk_141 = true := by decide +kernel
private def wBlk_142 : List ℕ := [13, 3, 29, 5, 17, 3, 5, 7, 73, 7, 23, 5, 3, 29, 41, 7]
private theorem checkBlk_ok_142 : checkBlk 2273 wBlk_142 = true := by decide +kernel
private def wBlk_143 : List ℕ := [17, 83, 19, 3, 3, 97, 29, 5, 43, 7, 3, 53, 79, 11, 151, 5]
private theorem checkBlk_ok_143 : checkBlk 2289 wBlk_143 = true := by decide +kernel
private def wBlk_144 : List ℕ := [89, 37, 3, 3, 5, 13, 47, 19, 17, 3, 31, 3, 7, 3, 17, 3]
private theorem checkBlk_ok_144 : checkBlk 2305 wBlk_144 = true := by decide +kernel
private def wBlk_145 : List ℕ := [3, 37, 19, 13, 3, 11, 19, 3, 11, 17, 3, 5, 7, 3, 31, 53]
private theorem checkBlk_ok_145 : checkBlk 2321 wBlk_145 = true := by decide +kernel
private def wBlk_146 : List ℕ := [31, 11, 41, 3, 31, 11, 5, 7, 5, 139, 3, 5, 3, 89, 7, 5]
private theorem checkBlk_ok_146 : checkBlk 2337 wBlk_146 = true := by decide +kernel
private def wBlk_147 : List ℕ := [3, 79, 5, 37, 19, 71, 53, 13, 31, 3, 7, 23, 31, 3, 19, 107]
private theorem checkBlk_ok_147 : checkBlk 2353 wBlk_147 = true := by decide +kernel
private def wBlk_148 : List ℕ := [19, 3, 47, 5, 5, 3, 37, 11, 89, 13, 3, 31, 41, 3, 5, 3]
private theorem checkBlk_ok_148 : checkBlk 2369 wBlk_148 = true := by decide +kernel
private def wBlk_149 : List ℕ := [13, 5, 53, 7, 29, 13, 37, 43, 3, 31, 53, 5, 17, 23, 151, 11]
private theorem checkBlk_ok_149 : checkBlk 2385 wBlk_149 = true := by decide +kernel
private def wBlk_150 : List ℕ := [3, 3, 89, 5, 11, 13, 3, 19, 7, 5, 13, 19, 23, 7, 5, 3]
private theorem checkBlk_ok_150 : checkBlk 2401 wBlk_150 = true := by decide +kernel
private def wBlk_151 : List ℕ := [37, 17, 37, 23, 5, 13, 23, 7, 17, 13, 23, 7, 3, 5, 37, 19]
private theorem checkBlk_ok_151 : checkBlk 2417 wBlk_151 = true := by decide +kernel
private def wBlk_152 : List ℕ := [13, 5, 3, 11, 3, 149, 37, 19, 3, 47, 5, 19, 19, 3, 3, 5]
private theorem checkBlk_ok_152 : checkBlk 2433 wBlk_152 = true := by decide +kernel
private def wBlk_153 : List ℕ := [71, 3, 3, 19, 3, 61, 41, 3, 3, 29, 3, 3, 3, 3, 31, 19]
private theorem checkBlk_ok_153 : checkBlk 2449 wBlk_153 = true := by decide +kernel
private def wBlk_154 : List ℕ := [61, 3, 19, 41, 3, 19, 229, 7, 29, 83, 11, 3, 43, 5, 61, 13]
private theorem checkBlk_ok_154 : checkBlk 2465 wBlk_154 = true := by decide +kernel
private def wBlk_155 : List ℕ := [61, 11, 7, 3, 53, 19, 31, 37, 11, 5, 3, 17, 29, 37, 107, 19]
private theorem checkBlk_ok_155 : checkBlk 2481 wBlk_155 = true := by decide +kernel
private def wBlk_156 : List ℕ := [17, 103, 7, 3, 11, 17, 5, 31, 3, 5, 3, 11, 5, 73, 3, 13]
private theorem checkBlk_ok_156 : checkBlk 2497 wBlk_156 = true := by decide +kernel
private def wBlk_157 : List ℕ := [59, 5, 3, 19, 3, 43, 29, 7, 7, 3, 23, 7, 5, 5, 19, 17]
private theorem checkBlk_ok_157 : checkBlk 2513 wBlk_157 = true := by decide +kernel
private def wBlk_158 : List ℕ := [19, 3, 13, 19, 107, 3, 29, 79, 11, 7, 3, 23, 71, 43, 11, 5]
private theorem checkBlk_ok_158 : checkBlk 2529 wBlk_158 = true := by decide +kernel
private def wBlk_159 : List ℕ := [3, 37, 5, 13, 11, 3, 17, 47, 3, 3, 53, 41, 23, 13, 17, 5]
private theorem checkBlk_ok_159 : checkBlk 2545 wBlk_159 = true := by decide +kernel
private def wBlk_160 : List ℕ := [3, 7, 3, 31, 5, 3, 19, 3, 5, 7, 11, 43, 37, 17, 7, 17]
private theorem checkBlk_ok_160 : checkBlk 2561 wBlk_160 = true := by decide +kernel
private def wBlk_161 : List ℕ := [43, 23, 3, 29, 23, 103, 3, 5, 3, 7, 11, 79, 11, 7, 79, 13]
private theorem checkBlk_ok_161 : checkBlk 2577 wBlk_161 = true := by decide +kernel
private def wBlk_162 : List ℕ := [13, 7, 17, 11, 3, 5, 3, 59, 53, 3, 29, 53, 47, 3, 5, 3]
private theorem checkBlk_ok_162 : checkBlk 2593 wBlk_162 = true := by decide +kernel
private def wBlk_163 : List ℕ := [19, 29, 41, 7, 3, 79, 59, 23, 7, 17, 13, 11, 3, 5, 109, 13]
private theorem checkBlk_ok_163 : checkBlk 2609 wBlk_163 = true := by decide +kernel
private def wBlk_164 : List ℕ := [19, 11, 5, 3, 3, 31, 5, 47, 5, 3, 43, 3, 139, 7, 101, 37]
private theorem checkBlk_ok_164 : checkBlk 2625 wBlk_164 = true := by decide +kernel
private def wBlk_165 : List ℕ := [23, 3, 163, 67, 3, 29, 59, 3, 11, 3, 11, 73, 3, 7, 5, 41]
private theorem checkBlk_ok_165 : checkBlk 2641 wBlk_165 = true := by decide +kernel
private def wBlk_166 : List ℕ := [19, 7, 19, 29, 73, 79, 37, 5, 43, 67, 3, 5, 79, 3, 139, 17]
private theorem checkBlk_ok_166 : checkBlk 2657 wBlk_166 = true := by decide +kernel
private def wBlk_167 : List ℕ := [17, 37, 31, 163, 3, 3, 5, 3, 7, 3, 17, 7, 3, 13, 13, 47]
private theorem checkBlk_ok_167 : checkBlk 2673 wBlk_167 = true := by decide +kernel
private def wBlk_168 : List ℕ := [13, 7, 17, 13, 17, 5, 103, 19, 89, 3, 11, 5, 3, 59, 3, 17]
private theorem checkBlk_ok_168 : checkBlk 2689 wBlk_168 = true := by decide +kernel
private def wBlk_169 : List ℕ := [5, 7, 61, 181, 5, 3, 11, 163, 31, 3, 19, 3, 61, 7, 11, 7]
private theorem checkBlk_ok_169 : checkBlk 2705 wBlk_169 = true := by decide +kernel
private def wBlk_170 : List ℕ := [17, 3, 7, 3, 61, 5, 11, 3, 31, 17, 29, 23, 3, 3, 7, 109]
private theorem checkBlk_ok_170 : checkBlk 2721 wBlk_170 = true := by decide +kernel
private def wBlk_171 : List ℕ := [3, 17, 3, 5, 19, 3, 19, 47, 11, 3, 13, 3, 19, 7, 7, 3]
private theorem checkBlk_ok_171 : checkBlk 2737 wBlk_171 = true := by decide +kernel
private def wBlk_172 : List ℕ := [17, 7, 71, 3, 3, 7, 5, 3, 7, 17, 3, 11, 7, 3, 3, 3]
private theorem checkBlk_ok_172 : checkBlk 2753 wBlk_172 = true := by decide +kernel
private def wBlk_173 : List ℕ := [43, 3, 13, 19, 23, 23, 19, 61, 5, 59, 3, 31, 7, 7, 5, 3]
private theorem checkBlk_ok_173 : checkBlk 2769 wBlk_173 = true := by decide +kernel
private def wBlk_174 : List ℕ := [7, 5, 83, 3, 23, 43, 107, 31, 19, 151, 5, 5, 13, 3, 17, 23]
private theorem checkBlk_ok_174 : checkBlk 2785 wBlk_174 = true := by decide +kernel
private def wBlk_175 : List ℕ := [71, 3, 37, 29, 7, 7, 3, 3, 5, 43, 11, 7, 5, 19, 17, 7]
private theorem checkBlk_ok_175 : checkBlk 2801 wBlk_175 = true := by decide +kernel
private def wBlk_176 : List ℕ := [5, 59, 3, 13, 7, 13, 7, 7, 5, 13, 47, 3, 5, 7, 41, 13]
private theorem checkBlk_ok_176 : checkBlk 2817 wBlk_176 = true := by decide +kernel
private def wBlk_177 : List ℕ := [5, 61, 3, 7, 5, 13, 3, 5, 13, 7, 3, 173, 19, 67, 3, 5]
private theorem checkBlk_ok_177 : checkBlk 2833 wBlk_177 = true := by decide +kernel
private def wBlk_178 : List ℕ := [61, 83, 5, 29, 3, 19, 17, 13, 31, 13, 23, 19, 3, 3, 41, 7]
private theorem checkBlk_ok_178 : checkBlk 2849 wBlk_178 = true := by decide +kernel
private def wBlk_179 : List ℕ := [3, 3, 7, 11, 7, 5, 7, 19, 11, 11, 31, 3, 29, 47, 11, 3]
private theorem checkBlk_ok_179 : checkBlk 2865 wBlk_179 = true := by decide +kernel
private def wBlk_180 : List ℕ := [7, 7, 29, 17, 19, 3, 3, 47, 3, 3, 5, 37, 29, 11, 3, 5]
private theorem checkBlk_ok_180 : checkBlk 2881 wBlk_180 = true := by decide +kernel
private def wBlk_181 : List ℕ := [3, 3, 23, 47, 13, 29, 5, 13, 3, 37, 29, 79, 11, 7, 11, 3]
private theorem checkBlk_ok_181 : checkBlk 2897 wBlk_181 = true := by decide +kernel
private def wBlk_182 : List ℕ := [37, 3, 83, 5, 5, 23, 29, 17, 13, 3, 11, 5, 13, 53, 3, 5]
private theorem checkBlk_ok_182 : checkBlk 2913 wBlk_182 = true := by decide +kernel
private def wBlk_183 : List ℕ := [19, 53, 31, 3, 3, 137, 3, 3, 11, 3, 3, 11, 113, 13, 13, 7]
private theorem checkBlk_ok_183 : checkBlk 2929 wBlk_183 = true := by decide +kernel
private def wBlk_184 : List ℕ := [5, 23, 43, 29, 31, 3, 3, 5, 3, 3, 19, 5, 37, 7, 23, 107]
private theorem checkBlk_ok_184 : checkBlk 2945 wBlk_184 = true := by decide +kernel
private def wBlk_185 : List ℕ := [11, 3, 3, 13, 37, 131, 3, 3, 7, 47, 13, 3, 5, 67, 7, 47]
private theorem checkBlk_ok_185 : checkBlk 2961 wBlk_185 = true := by decide +kernel
private def wBlk_186 : List ℕ := [5, 11, 23, 31, 5, 19, 7, 7, 109, 19, 5, 3, 17, 17, 3, 43]
private theorem checkBlk_ok_186 : checkBlk 2977 wBlk_186 = true := by decide +kernel
private def wBlk_187 : List ℕ := [19, 3, 3, 7, 3, 5, 5, 41]
private theorem checkBlk_ok_187 : checkBlk 2993 wBlk_187 = true := by decide +kernel

end OEIS_A103959_H1

theorem OMA.solution : OMA.R_oeis_a103959_R1.H1 := by
  intro n hn1 hn2
  by_cases h_0_187 : n ≤ 1504
  · by_cases h_0_93 : n ≤ 752
    · by_cases h_0_46 : n ≤ 384
      · by_cases h_0_23 : n ≤ 192
        · by_cases h_0_11 : n ≤ 96
          · by_cases h_0_5 : n ≤ 48
            · by_cases h_0_2 : n ≤ 32
              · by_cases h_0_1 : n ≤ 16
                · have hlen : n - 1 < OEIS_A103959_H1.wBlk_0.length := by
                    change n - 1 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 1 _ OEIS_A103959_H1.checkBlk_ok_0 (n - 1) hlen
                  rw [show 1 + (n - 1) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
                · have hlen : n - 17 < OEIS_A103959_H1.wBlk_1.length := by
                    change n - 17 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 17 _ OEIS_A103959_H1.checkBlk_ok_1 (n - 17) hlen
                  rw [show 17 + (n - 17) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 33 < OEIS_A103959_H1.wBlk_2.length := by
                  change n - 33 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 33 _ OEIS_A103959_H1.checkBlk_ok_2 (n - 33) hlen
                rw [show 33 + (n - 33) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
            · by_cases h_3_5 : n ≤ 80
              · by_cases h_3_4 : n ≤ 64
                · have hlen : n - 49 < OEIS_A103959_H1.wBlk_3.length := by
                    change n - 49 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 49 _ OEIS_A103959_H1.checkBlk_ok_3 (n - 49) hlen
                  rw [show 49 + (n - 49) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
                · have hlen : n - 65 < OEIS_A103959_H1.wBlk_4.length := by
                    change n - 65 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 65 _ OEIS_A103959_H1.checkBlk_ok_4 (n - 65) hlen
                  rw [show 65 + (n - 65) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 81 < OEIS_A103959_H1.wBlk_5.length := by
                  change n - 81 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 81 _ OEIS_A103959_H1.checkBlk_ok_5 (n - 81) hlen
                rw [show 81 + (n - 81) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
          · by_cases h_6_11 : n ≤ 144
            · by_cases h_6_8 : n ≤ 128
              · by_cases h_6_7 : n ≤ 112
                · have hlen : n - 97 < OEIS_A103959_H1.wBlk_6.length := by
                    change n - 97 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 97 _ OEIS_A103959_H1.checkBlk_ok_6 (n - 97) hlen
                  rw [show 97 + (n - 97) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
                · have hlen : n - 113 < OEIS_A103959_H1.wBlk_7.length := by
                    change n - 113 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 113 _ OEIS_A103959_H1.checkBlk_ok_7 (n - 113) hlen
                  rw [show 113 + (n - 113) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 129 < OEIS_A103959_H1.wBlk_8.length := by
                  change n - 129 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 129 _ OEIS_A103959_H1.checkBlk_ok_8 (n - 129) hlen
                rw [show 129 + (n - 129) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
            · by_cases h_9_11 : n ≤ 176
              · by_cases h_9_10 : n ≤ 160
                · have hlen : n - 145 < OEIS_A103959_H1.wBlk_9.length := by
                    change n - 145 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 145 _ OEIS_A103959_H1.checkBlk_ok_9 (n - 145) hlen
                  rw [show 145 + (n - 145) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
                · have hlen : n - 161 < OEIS_A103959_H1.wBlk_10.length := by
                    change n - 161 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 161 _ OEIS_A103959_H1.checkBlk_ok_10 (n - 161) hlen
                  rw [show 161 + (n - 161) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 177 < OEIS_A103959_H1.wBlk_11.length := by
                  change n - 177 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 177 _ OEIS_A103959_H1.checkBlk_ok_11 (n - 177) hlen
                rw [show 177 + (n - 177) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
        · by_cases h_12_23 : n ≤ 288
          · by_cases h_12_17 : n ≤ 240
            · by_cases h_12_14 : n ≤ 224
              · by_cases h_12_13 : n ≤ 208
                · have hlen : n - 193 < OEIS_A103959_H1.wBlk_12.length := by
                    change n - 193 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 193 _ OEIS_A103959_H1.checkBlk_ok_12 (n - 193) hlen
                  rw [show 193 + (n - 193) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
                · have hlen : n - 209 < OEIS_A103959_H1.wBlk_13.length := by
                    change n - 209 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 209 _ OEIS_A103959_H1.checkBlk_ok_13 (n - 209) hlen
                  rw [show 209 + (n - 209) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 225 < OEIS_A103959_H1.wBlk_14.length := by
                  change n - 225 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 225 _ OEIS_A103959_H1.checkBlk_ok_14 (n - 225) hlen
                rw [show 225 + (n - 225) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
            · by_cases h_15_17 : n ≤ 272
              · by_cases h_15_16 : n ≤ 256
                · have hlen : n - 241 < OEIS_A103959_H1.wBlk_15.length := by
                    change n - 241 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 241 _ OEIS_A103959_H1.checkBlk_ok_15 (n - 241) hlen
                  rw [show 241 + (n - 241) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
                · have hlen : n - 257 < OEIS_A103959_H1.wBlk_16.length := by
                    change n - 257 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 257 _ OEIS_A103959_H1.checkBlk_ok_16 (n - 257) hlen
                  rw [show 257 + (n - 257) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 273 < OEIS_A103959_H1.wBlk_17.length := by
                  change n - 273 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 273 _ OEIS_A103959_H1.checkBlk_ok_17 (n - 273) hlen
                rw [show 273 + (n - 273) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
          · by_cases h_18_23 : n ≤ 336
            · by_cases h_18_20 : n ≤ 320
              · by_cases h_18_19 : n ≤ 304
                · have hlen : n - 289 < OEIS_A103959_H1.wBlk_18.length := by
                    change n - 289 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 289 _ OEIS_A103959_H1.checkBlk_ok_18 (n - 289) hlen
                  rw [show 289 + (n - 289) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
                · have hlen : n - 305 < OEIS_A103959_H1.wBlk_19.length := by
                    change n - 305 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 305 _ OEIS_A103959_H1.checkBlk_ok_19 (n - 305) hlen
                  rw [show 305 + (n - 305) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 321 < OEIS_A103959_H1.wBlk_20.length := by
                  change n - 321 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 321 _ OEIS_A103959_H1.checkBlk_ok_20 (n - 321) hlen
                rw [show 321 + (n - 321) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
            · by_cases h_21_23 : n ≤ 368
              · by_cases h_21_22 : n ≤ 352
                · have hlen : n - 337 < OEIS_A103959_H1.wBlk_21.length := by
                    change n - 337 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 337 _ OEIS_A103959_H1.checkBlk_ok_21 (n - 337) hlen
                  rw [show 337 + (n - 337) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
                · have hlen : n - 353 < OEIS_A103959_H1.wBlk_22.length := by
                    change n - 353 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 353 _ OEIS_A103959_H1.checkBlk_ok_22 (n - 353) hlen
                  rw [show 353 + (n - 353) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 369 < OEIS_A103959_H1.wBlk_23.length := by
                  change n - 369 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 369 _ OEIS_A103959_H1.checkBlk_ok_23 (n - 369) hlen
                rw [show 369 + (n - 369) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
      · by_cases h_24_46 : n ≤ 576
        · by_cases h_24_35 : n ≤ 480
          · by_cases h_24_29 : n ≤ 432
            · by_cases h_24_26 : n ≤ 416
              · by_cases h_24_25 : n ≤ 400
                · have hlen : n - 385 < OEIS_A103959_H1.wBlk_24.length := by
                    change n - 385 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 385 _ OEIS_A103959_H1.checkBlk_ok_24 (n - 385) hlen
                  rw [show 385 + (n - 385) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
                · have hlen : n - 401 < OEIS_A103959_H1.wBlk_25.length := by
                    change n - 401 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 401 _ OEIS_A103959_H1.checkBlk_ok_25 (n - 401) hlen
                  rw [show 401 + (n - 401) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 417 < OEIS_A103959_H1.wBlk_26.length := by
                  change n - 417 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 417 _ OEIS_A103959_H1.checkBlk_ok_26 (n - 417) hlen
                rw [show 417 + (n - 417) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
            · by_cases h_27_29 : n ≤ 464
              · by_cases h_27_28 : n ≤ 448
                · have hlen : n - 433 < OEIS_A103959_H1.wBlk_27.length := by
                    change n - 433 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 433 _ OEIS_A103959_H1.checkBlk_ok_27 (n - 433) hlen
                  rw [show 433 + (n - 433) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
                · have hlen : n - 449 < OEIS_A103959_H1.wBlk_28.length := by
                    change n - 449 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 449 _ OEIS_A103959_H1.checkBlk_ok_28 (n - 449) hlen
                  rw [show 449 + (n - 449) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 465 < OEIS_A103959_H1.wBlk_29.length := by
                  change n - 465 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 465 _ OEIS_A103959_H1.checkBlk_ok_29 (n - 465) hlen
                rw [show 465 + (n - 465) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
          · by_cases h_30_35 : n ≤ 528
            · by_cases h_30_32 : n ≤ 512
              · by_cases h_30_31 : n ≤ 496
                · have hlen : n - 481 < OEIS_A103959_H1.wBlk_30.length := by
                    change n - 481 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 481 _ OEIS_A103959_H1.checkBlk_ok_30 (n - 481) hlen
                  rw [show 481 + (n - 481) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
                · have hlen : n - 497 < OEIS_A103959_H1.wBlk_31.length := by
                    change n - 497 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 497 _ OEIS_A103959_H1.checkBlk_ok_31 (n - 497) hlen
                  rw [show 497 + (n - 497) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 513 < OEIS_A103959_H1.wBlk_32.length := by
                  change n - 513 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 513 _ OEIS_A103959_H1.checkBlk_ok_32 (n - 513) hlen
                rw [show 513 + (n - 513) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
            · by_cases h_33_35 : n ≤ 560
              · by_cases h_33_34 : n ≤ 544
                · have hlen : n - 529 < OEIS_A103959_H1.wBlk_33.length := by
                    change n - 529 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 529 _ OEIS_A103959_H1.checkBlk_ok_33 (n - 529) hlen
                  rw [show 529 + (n - 529) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
                · have hlen : n - 545 < OEIS_A103959_H1.wBlk_34.length := by
                    change n - 545 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 545 _ OEIS_A103959_H1.checkBlk_ok_34 (n - 545) hlen
                  rw [show 545 + (n - 545) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 561 < OEIS_A103959_H1.wBlk_35.length := by
                  change n - 561 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 561 _ OEIS_A103959_H1.checkBlk_ok_35 (n - 561) hlen
                rw [show 561 + (n - 561) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
        · by_cases h_36_46 : n ≤ 672
          · by_cases h_36_41 : n ≤ 624
            · by_cases h_36_38 : n ≤ 608
              · by_cases h_36_37 : n ≤ 592
                · have hlen : n - 577 < OEIS_A103959_H1.wBlk_36.length := by
                    change n - 577 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 577 _ OEIS_A103959_H1.checkBlk_ok_36 (n - 577) hlen
                  rw [show 577 + (n - 577) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
                · have hlen : n - 593 < OEIS_A103959_H1.wBlk_37.length := by
                    change n - 593 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 593 _ OEIS_A103959_H1.checkBlk_ok_37 (n - 593) hlen
                  rw [show 593 + (n - 593) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 609 < OEIS_A103959_H1.wBlk_38.length := by
                  change n - 609 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 609 _ OEIS_A103959_H1.checkBlk_ok_38 (n - 609) hlen
                rw [show 609 + (n - 609) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
            · by_cases h_39_41 : n ≤ 656
              · by_cases h_39_40 : n ≤ 640
                · have hlen : n - 625 < OEIS_A103959_H1.wBlk_39.length := by
                    change n - 625 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 625 _ OEIS_A103959_H1.checkBlk_ok_39 (n - 625) hlen
                  rw [show 625 + (n - 625) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
                · have hlen : n - 641 < OEIS_A103959_H1.wBlk_40.length := by
                    change n - 641 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 641 _ OEIS_A103959_H1.checkBlk_ok_40 (n - 641) hlen
                  rw [show 641 + (n - 641) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 657 < OEIS_A103959_H1.wBlk_41.length := by
                  change n - 657 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 657 _ OEIS_A103959_H1.checkBlk_ok_41 (n - 657) hlen
                rw [show 657 + (n - 657) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
          · by_cases h_42_46 : n ≤ 720
            · by_cases h_42_44 : n ≤ 704
              · by_cases h_42_43 : n ≤ 688
                · have hlen : n - 673 < OEIS_A103959_H1.wBlk_42.length := by
                    change n - 673 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 673 _ OEIS_A103959_H1.checkBlk_ok_42 (n - 673) hlen
                  rw [show 673 + (n - 673) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
                · have hlen : n - 689 < OEIS_A103959_H1.wBlk_43.length := by
                    change n - 689 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 689 _ OEIS_A103959_H1.checkBlk_ok_43 (n - 689) hlen
                  rw [show 689 + (n - 689) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 705 < OEIS_A103959_H1.wBlk_44.length := by
                  change n - 705 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 705 _ OEIS_A103959_H1.checkBlk_ok_44 (n - 705) hlen
                rw [show 705 + (n - 705) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
            · by_cases h_45_46 : n ≤ 736
              · have hlen : n - 721 < OEIS_A103959_H1.wBlk_45.length := by
                  change n - 721 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 721 _ OEIS_A103959_H1.checkBlk_ok_45 (n - 721) hlen
                rw [show 721 + (n - 721) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 737 < OEIS_A103959_H1.wBlk_46.length := by
                  change n - 737 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 737 _ OEIS_A103959_H1.checkBlk_ok_46 (n - 737) hlen
                rw [show 737 + (n - 737) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
    · by_cases h_47_93 : n ≤ 1136
      · by_cases h_47_70 : n ≤ 944
        · by_cases h_47_58 : n ≤ 848
          · by_cases h_47_52 : n ≤ 800
            · by_cases h_47_49 : n ≤ 784
              · by_cases h_47_48 : n ≤ 768
                · have hlen : n - 753 < OEIS_A103959_H1.wBlk_47.length := by
                    change n - 753 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 753 _ OEIS_A103959_H1.checkBlk_ok_47 (n - 753) hlen
                  rw [show 753 + (n - 753) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
                · have hlen : n - 769 < OEIS_A103959_H1.wBlk_48.length := by
                    change n - 769 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 769 _ OEIS_A103959_H1.checkBlk_ok_48 (n - 769) hlen
                  rw [show 769 + (n - 769) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 785 < OEIS_A103959_H1.wBlk_49.length := by
                  change n - 785 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 785 _ OEIS_A103959_H1.checkBlk_ok_49 (n - 785) hlen
                rw [show 785 + (n - 785) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
            · by_cases h_50_52 : n ≤ 832
              · by_cases h_50_51 : n ≤ 816
                · have hlen : n - 801 < OEIS_A103959_H1.wBlk_50.length := by
                    change n - 801 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 801 _ OEIS_A103959_H1.checkBlk_ok_50 (n - 801) hlen
                  rw [show 801 + (n - 801) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
                · have hlen : n - 817 < OEIS_A103959_H1.wBlk_51.length := by
                    change n - 817 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 817 _ OEIS_A103959_H1.checkBlk_ok_51 (n - 817) hlen
                  rw [show 817 + (n - 817) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 833 < OEIS_A103959_H1.wBlk_52.length := by
                  change n - 833 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 833 _ OEIS_A103959_H1.checkBlk_ok_52 (n - 833) hlen
                rw [show 833 + (n - 833) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
          · by_cases h_53_58 : n ≤ 896
            · by_cases h_53_55 : n ≤ 880
              · by_cases h_53_54 : n ≤ 864
                · have hlen : n - 849 < OEIS_A103959_H1.wBlk_53.length := by
                    change n - 849 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 849 _ OEIS_A103959_H1.checkBlk_ok_53 (n - 849) hlen
                  rw [show 849 + (n - 849) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
                · have hlen : n - 865 < OEIS_A103959_H1.wBlk_54.length := by
                    change n - 865 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 865 _ OEIS_A103959_H1.checkBlk_ok_54 (n - 865) hlen
                  rw [show 865 + (n - 865) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 881 < OEIS_A103959_H1.wBlk_55.length := by
                  change n - 881 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 881 _ OEIS_A103959_H1.checkBlk_ok_55 (n - 881) hlen
                rw [show 881 + (n - 881) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
            · by_cases h_56_58 : n ≤ 928
              · by_cases h_56_57 : n ≤ 912
                · have hlen : n - 897 < OEIS_A103959_H1.wBlk_56.length := by
                    change n - 897 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 897 _ OEIS_A103959_H1.checkBlk_ok_56 (n - 897) hlen
                  rw [show 897 + (n - 897) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
                · have hlen : n - 913 < OEIS_A103959_H1.wBlk_57.length := by
                    change n - 913 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 913 _ OEIS_A103959_H1.checkBlk_ok_57 (n - 913) hlen
                  rw [show 913 + (n - 913) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 929 < OEIS_A103959_H1.wBlk_58.length := by
                  change n - 929 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 929 _ OEIS_A103959_H1.checkBlk_ok_58 (n - 929) hlen
                rw [show 929 + (n - 929) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
        · by_cases h_59_70 : n ≤ 1040
          · by_cases h_59_64 : n ≤ 992
            · by_cases h_59_61 : n ≤ 976
              · by_cases h_59_60 : n ≤ 960
                · have hlen : n - 945 < OEIS_A103959_H1.wBlk_59.length := by
                    change n - 945 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 945 _ OEIS_A103959_H1.checkBlk_ok_59 (n - 945) hlen
                  rw [show 945 + (n - 945) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
                · have hlen : n - 961 < OEIS_A103959_H1.wBlk_60.length := by
                    change n - 961 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 961 _ OEIS_A103959_H1.checkBlk_ok_60 (n - 961) hlen
                  rw [show 961 + (n - 961) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 977 < OEIS_A103959_H1.wBlk_61.length := by
                  change n - 977 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 977 _ OEIS_A103959_H1.checkBlk_ok_61 (n - 977) hlen
                rw [show 977 + (n - 977) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
            · by_cases h_62_64 : n ≤ 1024
              · by_cases h_62_63 : n ≤ 1008
                · have hlen : n - 993 < OEIS_A103959_H1.wBlk_62.length := by
                    change n - 993 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 993 _ OEIS_A103959_H1.checkBlk_ok_62 (n - 993) hlen
                  rw [show 993 + (n - 993) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
                · have hlen : n - 1009 < OEIS_A103959_H1.wBlk_63.length := by
                    change n - 1009 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 1009 _ OEIS_A103959_H1.checkBlk_ok_63 (n - 1009) hlen
                  rw [show 1009 + (n - 1009) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 1025 < OEIS_A103959_H1.wBlk_64.length := by
                  change n - 1025 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 1025 _ OEIS_A103959_H1.checkBlk_ok_64 (n - 1025) hlen
                rw [show 1025 + (n - 1025) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
          · by_cases h_65_70 : n ≤ 1088
            · by_cases h_65_67 : n ≤ 1072
              · by_cases h_65_66 : n ≤ 1056
                · have hlen : n - 1041 < OEIS_A103959_H1.wBlk_65.length := by
                    change n - 1041 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 1041 _ OEIS_A103959_H1.checkBlk_ok_65 (n - 1041) hlen
                  rw [show 1041 + (n - 1041) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
                · have hlen : n - 1057 < OEIS_A103959_H1.wBlk_66.length := by
                    change n - 1057 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 1057 _ OEIS_A103959_H1.checkBlk_ok_66 (n - 1057) hlen
                  rw [show 1057 + (n - 1057) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 1073 < OEIS_A103959_H1.wBlk_67.length := by
                  change n - 1073 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 1073 _ OEIS_A103959_H1.checkBlk_ok_67 (n - 1073) hlen
                rw [show 1073 + (n - 1073) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
            · by_cases h_68_70 : n ≤ 1120
              · by_cases h_68_69 : n ≤ 1104
                · have hlen : n - 1089 < OEIS_A103959_H1.wBlk_68.length := by
                    change n - 1089 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 1089 _ OEIS_A103959_H1.checkBlk_ok_68 (n - 1089) hlen
                  rw [show 1089 + (n - 1089) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
                · have hlen : n - 1105 < OEIS_A103959_H1.wBlk_69.length := by
                    change n - 1105 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 1105 _ OEIS_A103959_H1.checkBlk_ok_69 (n - 1105) hlen
                  rw [show 1105 + (n - 1105) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 1121 < OEIS_A103959_H1.wBlk_70.length := by
                  change n - 1121 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 1121 _ OEIS_A103959_H1.checkBlk_ok_70 (n - 1121) hlen
                rw [show 1121 + (n - 1121) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
      · by_cases h_71_93 : n ≤ 1328
        · by_cases h_71_82 : n ≤ 1232
          · by_cases h_71_76 : n ≤ 1184
            · by_cases h_71_73 : n ≤ 1168
              · by_cases h_71_72 : n ≤ 1152
                · have hlen : n - 1137 < OEIS_A103959_H1.wBlk_71.length := by
                    change n - 1137 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 1137 _ OEIS_A103959_H1.checkBlk_ok_71 (n - 1137) hlen
                  rw [show 1137 + (n - 1137) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
                · have hlen : n - 1153 < OEIS_A103959_H1.wBlk_72.length := by
                    change n - 1153 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 1153 _ OEIS_A103959_H1.checkBlk_ok_72 (n - 1153) hlen
                  rw [show 1153 + (n - 1153) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 1169 < OEIS_A103959_H1.wBlk_73.length := by
                  change n - 1169 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 1169 _ OEIS_A103959_H1.checkBlk_ok_73 (n - 1169) hlen
                rw [show 1169 + (n - 1169) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
            · by_cases h_74_76 : n ≤ 1216
              · by_cases h_74_75 : n ≤ 1200
                · have hlen : n - 1185 < OEIS_A103959_H1.wBlk_74.length := by
                    change n - 1185 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 1185 _ OEIS_A103959_H1.checkBlk_ok_74 (n - 1185) hlen
                  rw [show 1185 + (n - 1185) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
                · have hlen : n - 1201 < OEIS_A103959_H1.wBlk_75.length := by
                    change n - 1201 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 1201 _ OEIS_A103959_H1.checkBlk_ok_75 (n - 1201) hlen
                  rw [show 1201 + (n - 1201) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 1217 < OEIS_A103959_H1.wBlk_76.length := by
                  change n - 1217 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 1217 _ OEIS_A103959_H1.checkBlk_ok_76 (n - 1217) hlen
                rw [show 1217 + (n - 1217) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
          · by_cases h_77_82 : n ≤ 1280
            · by_cases h_77_79 : n ≤ 1264
              · by_cases h_77_78 : n ≤ 1248
                · have hlen : n - 1233 < OEIS_A103959_H1.wBlk_77.length := by
                    change n - 1233 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 1233 _ OEIS_A103959_H1.checkBlk_ok_77 (n - 1233) hlen
                  rw [show 1233 + (n - 1233) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
                · have hlen : n - 1249 < OEIS_A103959_H1.wBlk_78.length := by
                    change n - 1249 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 1249 _ OEIS_A103959_H1.checkBlk_ok_78 (n - 1249) hlen
                  rw [show 1249 + (n - 1249) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 1265 < OEIS_A103959_H1.wBlk_79.length := by
                  change n - 1265 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 1265 _ OEIS_A103959_H1.checkBlk_ok_79 (n - 1265) hlen
                rw [show 1265 + (n - 1265) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
            · by_cases h_80_82 : n ≤ 1312
              · by_cases h_80_81 : n ≤ 1296
                · have hlen : n - 1281 < OEIS_A103959_H1.wBlk_80.length := by
                    change n - 1281 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 1281 _ OEIS_A103959_H1.checkBlk_ok_80 (n - 1281) hlen
                  rw [show 1281 + (n - 1281) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
                · have hlen : n - 1297 < OEIS_A103959_H1.wBlk_81.length := by
                    change n - 1297 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 1297 _ OEIS_A103959_H1.checkBlk_ok_81 (n - 1297) hlen
                  rw [show 1297 + (n - 1297) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 1313 < OEIS_A103959_H1.wBlk_82.length := by
                  change n - 1313 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 1313 _ OEIS_A103959_H1.checkBlk_ok_82 (n - 1313) hlen
                rw [show 1313 + (n - 1313) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
        · by_cases h_83_93 : n ≤ 1424
          · by_cases h_83_88 : n ≤ 1376
            · by_cases h_83_85 : n ≤ 1360
              · by_cases h_83_84 : n ≤ 1344
                · have hlen : n - 1329 < OEIS_A103959_H1.wBlk_83.length := by
                    change n - 1329 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 1329 _ OEIS_A103959_H1.checkBlk_ok_83 (n - 1329) hlen
                  rw [show 1329 + (n - 1329) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
                · have hlen : n - 1345 < OEIS_A103959_H1.wBlk_84.length := by
                    change n - 1345 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 1345 _ OEIS_A103959_H1.checkBlk_ok_84 (n - 1345) hlen
                  rw [show 1345 + (n - 1345) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 1361 < OEIS_A103959_H1.wBlk_85.length := by
                  change n - 1361 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 1361 _ OEIS_A103959_H1.checkBlk_ok_85 (n - 1361) hlen
                rw [show 1361 + (n - 1361) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
            · by_cases h_86_88 : n ≤ 1408
              · by_cases h_86_87 : n ≤ 1392
                · have hlen : n - 1377 < OEIS_A103959_H1.wBlk_86.length := by
                    change n - 1377 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 1377 _ OEIS_A103959_H1.checkBlk_ok_86 (n - 1377) hlen
                  rw [show 1377 + (n - 1377) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
                · have hlen : n - 1393 < OEIS_A103959_H1.wBlk_87.length := by
                    change n - 1393 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 1393 _ OEIS_A103959_H1.checkBlk_ok_87 (n - 1393) hlen
                  rw [show 1393 + (n - 1393) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 1409 < OEIS_A103959_H1.wBlk_88.length := by
                  change n - 1409 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 1409 _ OEIS_A103959_H1.checkBlk_ok_88 (n - 1409) hlen
                rw [show 1409 + (n - 1409) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
          · by_cases h_89_93 : n ≤ 1472
            · by_cases h_89_91 : n ≤ 1456
              · by_cases h_89_90 : n ≤ 1440
                · have hlen : n - 1425 < OEIS_A103959_H1.wBlk_89.length := by
                    change n - 1425 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 1425 _ OEIS_A103959_H1.checkBlk_ok_89 (n - 1425) hlen
                  rw [show 1425 + (n - 1425) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
                · have hlen : n - 1441 < OEIS_A103959_H1.wBlk_90.length := by
                    change n - 1441 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 1441 _ OEIS_A103959_H1.checkBlk_ok_90 (n - 1441) hlen
                  rw [show 1441 + (n - 1441) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 1457 < OEIS_A103959_H1.wBlk_91.length := by
                  change n - 1457 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 1457 _ OEIS_A103959_H1.checkBlk_ok_91 (n - 1457) hlen
                rw [show 1457 + (n - 1457) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
            · by_cases h_92_93 : n ≤ 1488
              · have hlen : n - 1473 < OEIS_A103959_H1.wBlk_92.length := by
                  change n - 1473 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 1473 _ OEIS_A103959_H1.checkBlk_ok_92 (n - 1473) hlen
                rw [show 1473 + (n - 1473) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 1489 < OEIS_A103959_H1.wBlk_93.length := by
                  change n - 1489 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 1489 _ OEIS_A103959_H1.checkBlk_ok_93 (n - 1489) hlen
                rw [show 1489 + (n - 1489) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
  · by_cases h_94_187 : n ≤ 2256
    · by_cases h_94_140 : n ≤ 1888
      · by_cases h_94_117 : n ≤ 1696
        · by_cases h_94_105 : n ≤ 1600
          · by_cases h_94_99 : n ≤ 1552
            · by_cases h_94_96 : n ≤ 1536
              · by_cases h_94_95 : n ≤ 1520
                · have hlen : n - 1505 < OEIS_A103959_H1.wBlk_94.length := by
                    change n - 1505 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 1505 _ OEIS_A103959_H1.checkBlk_ok_94 (n - 1505) hlen
                  rw [show 1505 + (n - 1505) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
                · have hlen : n - 1521 < OEIS_A103959_H1.wBlk_95.length := by
                    change n - 1521 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 1521 _ OEIS_A103959_H1.checkBlk_ok_95 (n - 1521) hlen
                  rw [show 1521 + (n - 1521) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 1537 < OEIS_A103959_H1.wBlk_96.length := by
                  change n - 1537 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 1537 _ OEIS_A103959_H1.checkBlk_ok_96 (n - 1537) hlen
                rw [show 1537 + (n - 1537) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
            · by_cases h_97_99 : n ≤ 1584
              · by_cases h_97_98 : n ≤ 1568
                · have hlen : n - 1553 < OEIS_A103959_H1.wBlk_97.length := by
                    change n - 1553 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 1553 _ OEIS_A103959_H1.checkBlk_ok_97 (n - 1553) hlen
                  rw [show 1553 + (n - 1553) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
                · have hlen : n - 1569 < OEIS_A103959_H1.wBlk_98.length := by
                    change n - 1569 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 1569 _ OEIS_A103959_H1.checkBlk_ok_98 (n - 1569) hlen
                  rw [show 1569 + (n - 1569) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 1585 < OEIS_A103959_H1.wBlk_99.length := by
                  change n - 1585 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 1585 _ OEIS_A103959_H1.checkBlk_ok_99 (n - 1585) hlen
                rw [show 1585 + (n - 1585) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
          · by_cases h_100_105 : n ≤ 1648
            · by_cases h_100_102 : n ≤ 1632
              · by_cases h_100_101 : n ≤ 1616
                · have hlen : n - 1601 < OEIS_A103959_H1.wBlk_100.length := by
                    change n - 1601 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 1601 _ OEIS_A103959_H1.checkBlk_ok_100 (n - 1601) hlen
                  rw [show 1601 + (n - 1601) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
                · have hlen : n - 1617 < OEIS_A103959_H1.wBlk_101.length := by
                    change n - 1617 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 1617 _ OEIS_A103959_H1.checkBlk_ok_101 (n - 1617) hlen
                  rw [show 1617 + (n - 1617) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 1633 < OEIS_A103959_H1.wBlk_102.length := by
                  change n - 1633 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 1633 _ OEIS_A103959_H1.checkBlk_ok_102 (n - 1633) hlen
                rw [show 1633 + (n - 1633) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
            · by_cases h_103_105 : n ≤ 1680
              · by_cases h_103_104 : n ≤ 1664
                · have hlen : n - 1649 < OEIS_A103959_H1.wBlk_103.length := by
                    change n - 1649 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 1649 _ OEIS_A103959_H1.checkBlk_ok_103 (n - 1649) hlen
                  rw [show 1649 + (n - 1649) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
                · have hlen : n - 1665 < OEIS_A103959_H1.wBlk_104.length := by
                    change n - 1665 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 1665 _ OEIS_A103959_H1.checkBlk_ok_104 (n - 1665) hlen
                  rw [show 1665 + (n - 1665) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 1681 < OEIS_A103959_H1.wBlk_105.length := by
                  change n - 1681 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 1681 _ OEIS_A103959_H1.checkBlk_ok_105 (n - 1681) hlen
                rw [show 1681 + (n - 1681) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
        · by_cases h_106_117 : n ≤ 1792
          · by_cases h_106_111 : n ≤ 1744
            · by_cases h_106_108 : n ≤ 1728
              · by_cases h_106_107 : n ≤ 1712
                · have hlen : n - 1697 < OEIS_A103959_H1.wBlk_106.length := by
                    change n - 1697 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 1697 _ OEIS_A103959_H1.checkBlk_ok_106 (n - 1697) hlen
                  rw [show 1697 + (n - 1697) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
                · have hlen : n - 1713 < OEIS_A103959_H1.wBlk_107.length := by
                    change n - 1713 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 1713 _ OEIS_A103959_H1.checkBlk_ok_107 (n - 1713) hlen
                  rw [show 1713 + (n - 1713) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 1729 < OEIS_A103959_H1.wBlk_108.length := by
                  change n - 1729 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 1729 _ OEIS_A103959_H1.checkBlk_ok_108 (n - 1729) hlen
                rw [show 1729 + (n - 1729) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
            · by_cases h_109_111 : n ≤ 1776
              · by_cases h_109_110 : n ≤ 1760
                · have hlen : n - 1745 < OEIS_A103959_H1.wBlk_109.length := by
                    change n - 1745 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 1745 _ OEIS_A103959_H1.checkBlk_ok_109 (n - 1745) hlen
                  rw [show 1745 + (n - 1745) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
                · have hlen : n - 1761 < OEIS_A103959_H1.wBlk_110.length := by
                    change n - 1761 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 1761 _ OEIS_A103959_H1.checkBlk_ok_110 (n - 1761) hlen
                  rw [show 1761 + (n - 1761) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 1777 < OEIS_A103959_H1.wBlk_111.length := by
                  change n - 1777 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 1777 _ OEIS_A103959_H1.checkBlk_ok_111 (n - 1777) hlen
                rw [show 1777 + (n - 1777) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
          · by_cases h_112_117 : n ≤ 1840
            · by_cases h_112_114 : n ≤ 1824
              · by_cases h_112_113 : n ≤ 1808
                · have hlen : n - 1793 < OEIS_A103959_H1.wBlk_112.length := by
                    change n - 1793 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 1793 _ OEIS_A103959_H1.checkBlk_ok_112 (n - 1793) hlen
                  rw [show 1793 + (n - 1793) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
                · have hlen : n - 1809 < OEIS_A103959_H1.wBlk_113.length := by
                    change n - 1809 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 1809 _ OEIS_A103959_H1.checkBlk_ok_113 (n - 1809) hlen
                  rw [show 1809 + (n - 1809) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 1825 < OEIS_A103959_H1.wBlk_114.length := by
                  change n - 1825 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 1825 _ OEIS_A103959_H1.checkBlk_ok_114 (n - 1825) hlen
                rw [show 1825 + (n - 1825) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
            · by_cases h_115_117 : n ≤ 1872
              · by_cases h_115_116 : n ≤ 1856
                · have hlen : n - 1841 < OEIS_A103959_H1.wBlk_115.length := by
                    change n - 1841 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 1841 _ OEIS_A103959_H1.checkBlk_ok_115 (n - 1841) hlen
                  rw [show 1841 + (n - 1841) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
                · have hlen : n - 1857 < OEIS_A103959_H1.wBlk_116.length := by
                    change n - 1857 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 1857 _ OEIS_A103959_H1.checkBlk_ok_116 (n - 1857) hlen
                  rw [show 1857 + (n - 1857) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 1873 < OEIS_A103959_H1.wBlk_117.length := by
                  change n - 1873 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 1873 _ OEIS_A103959_H1.checkBlk_ok_117 (n - 1873) hlen
                rw [show 1873 + (n - 1873) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
      · by_cases h_118_140 : n ≤ 2080
        · by_cases h_118_129 : n ≤ 1984
          · by_cases h_118_123 : n ≤ 1936
            · by_cases h_118_120 : n ≤ 1920
              · by_cases h_118_119 : n ≤ 1904
                · have hlen : n - 1889 < OEIS_A103959_H1.wBlk_118.length := by
                    change n - 1889 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 1889 _ OEIS_A103959_H1.checkBlk_ok_118 (n - 1889) hlen
                  rw [show 1889 + (n - 1889) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
                · have hlen : n - 1905 < OEIS_A103959_H1.wBlk_119.length := by
                    change n - 1905 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 1905 _ OEIS_A103959_H1.checkBlk_ok_119 (n - 1905) hlen
                  rw [show 1905 + (n - 1905) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 1921 < OEIS_A103959_H1.wBlk_120.length := by
                  change n - 1921 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 1921 _ OEIS_A103959_H1.checkBlk_ok_120 (n - 1921) hlen
                rw [show 1921 + (n - 1921) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
            · by_cases h_121_123 : n ≤ 1968
              · by_cases h_121_122 : n ≤ 1952
                · have hlen : n - 1937 < OEIS_A103959_H1.wBlk_121.length := by
                    change n - 1937 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 1937 _ OEIS_A103959_H1.checkBlk_ok_121 (n - 1937) hlen
                  rw [show 1937 + (n - 1937) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
                · have hlen : n - 1953 < OEIS_A103959_H1.wBlk_122.length := by
                    change n - 1953 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 1953 _ OEIS_A103959_H1.checkBlk_ok_122 (n - 1953) hlen
                  rw [show 1953 + (n - 1953) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 1969 < OEIS_A103959_H1.wBlk_123.length := by
                  change n - 1969 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 1969 _ OEIS_A103959_H1.checkBlk_ok_123 (n - 1969) hlen
                rw [show 1969 + (n - 1969) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
          · by_cases h_124_129 : n ≤ 2032
            · by_cases h_124_126 : n ≤ 2016
              · by_cases h_124_125 : n ≤ 2000
                · have hlen : n - 1985 < OEIS_A103959_H1.wBlk_124.length := by
                    change n - 1985 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 1985 _ OEIS_A103959_H1.checkBlk_ok_124 (n - 1985) hlen
                  rw [show 1985 + (n - 1985) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
                · have hlen : n - 2001 < OEIS_A103959_H1.wBlk_125.length := by
                    change n - 2001 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 2001 _ OEIS_A103959_H1.checkBlk_ok_125 (n - 2001) hlen
                  rw [show 2001 + (n - 2001) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 2017 < OEIS_A103959_H1.wBlk_126.length := by
                  change n - 2017 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 2017 _ OEIS_A103959_H1.checkBlk_ok_126 (n - 2017) hlen
                rw [show 2017 + (n - 2017) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
            · by_cases h_127_129 : n ≤ 2064
              · by_cases h_127_128 : n ≤ 2048
                · have hlen : n - 2033 < OEIS_A103959_H1.wBlk_127.length := by
                    change n - 2033 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 2033 _ OEIS_A103959_H1.checkBlk_ok_127 (n - 2033) hlen
                  rw [show 2033 + (n - 2033) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
                · have hlen : n - 2049 < OEIS_A103959_H1.wBlk_128.length := by
                    change n - 2049 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 2049 _ OEIS_A103959_H1.checkBlk_ok_128 (n - 2049) hlen
                  rw [show 2049 + (n - 2049) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 2065 < OEIS_A103959_H1.wBlk_129.length := by
                  change n - 2065 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 2065 _ OEIS_A103959_H1.checkBlk_ok_129 (n - 2065) hlen
                rw [show 2065 + (n - 2065) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
        · by_cases h_130_140 : n ≤ 2176
          · by_cases h_130_135 : n ≤ 2128
            · by_cases h_130_132 : n ≤ 2112
              · by_cases h_130_131 : n ≤ 2096
                · have hlen : n - 2081 < OEIS_A103959_H1.wBlk_130.length := by
                    change n - 2081 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 2081 _ OEIS_A103959_H1.checkBlk_ok_130 (n - 2081) hlen
                  rw [show 2081 + (n - 2081) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
                · have hlen : n - 2097 < OEIS_A103959_H1.wBlk_131.length := by
                    change n - 2097 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 2097 _ OEIS_A103959_H1.checkBlk_ok_131 (n - 2097) hlen
                  rw [show 2097 + (n - 2097) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 2113 < OEIS_A103959_H1.wBlk_132.length := by
                  change n - 2113 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 2113 _ OEIS_A103959_H1.checkBlk_ok_132 (n - 2113) hlen
                rw [show 2113 + (n - 2113) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
            · by_cases h_133_135 : n ≤ 2160
              · by_cases h_133_134 : n ≤ 2144
                · have hlen : n - 2129 < OEIS_A103959_H1.wBlk_133.length := by
                    change n - 2129 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 2129 _ OEIS_A103959_H1.checkBlk_ok_133 (n - 2129) hlen
                  rw [show 2129 + (n - 2129) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
                · have hlen : n - 2145 < OEIS_A103959_H1.wBlk_134.length := by
                    change n - 2145 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 2145 _ OEIS_A103959_H1.checkBlk_ok_134 (n - 2145) hlen
                  rw [show 2145 + (n - 2145) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 2161 < OEIS_A103959_H1.wBlk_135.length := by
                  change n - 2161 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 2161 _ OEIS_A103959_H1.checkBlk_ok_135 (n - 2161) hlen
                rw [show 2161 + (n - 2161) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
          · by_cases h_136_140 : n ≤ 2224
            · by_cases h_136_138 : n ≤ 2208
              · by_cases h_136_137 : n ≤ 2192
                · have hlen : n - 2177 < OEIS_A103959_H1.wBlk_136.length := by
                    change n - 2177 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 2177 _ OEIS_A103959_H1.checkBlk_ok_136 (n - 2177) hlen
                  rw [show 2177 + (n - 2177) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
                · have hlen : n - 2193 < OEIS_A103959_H1.wBlk_137.length := by
                    change n - 2193 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 2193 _ OEIS_A103959_H1.checkBlk_ok_137 (n - 2193) hlen
                  rw [show 2193 + (n - 2193) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 2209 < OEIS_A103959_H1.wBlk_138.length := by
                  change n - 2209 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 2209 _ OEIS_A103959_H1.checkBlk_ok_138 (n - 2209) hlen
                rw [show 2209 + (n - 2209) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
            · by_cases h_139_140 : n ≤ 2240
              · have hlen : n - 2225 < OEIS_A103959_H1.wBlk_139.length := by
                  change n - 2225 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 2225 _ OEIS_A103959_H1.checkBlk_ok_139 (n - 2225) hlen
                rw [show 2225 + (n - 2225) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 2241 < OEIS_A103959_H1.wBlk_140.length := by
                  change n - 2241 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 2241 _ OEIS_A103959_H1.checkBlk_ok_140 (n - 2241) hlen
                rw [show 2241 + (n - 2241) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
    · by_cases h_141_187 : n ≤ 2640
      · by_cases h_141_164 : n ≤ 2448
        · by_cases h_141_152 : n ≤ 2352
          · by_cases h_141_146 : n ≤ 2304
            · by_cases h_141_143 : n ≤ 2288
              · by_cases h_141_142 : n ≤ 2272
                · have hlen : n - 2257 < OEIS_A103959_H1.wBlk_141.length := by
                    change n - 2257 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 2257 _ OEIS_A103959_H1.checkBlk_ok_141 (n - 2257) hlen
                  rw [show 2257 + (n - 2257) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
                · have hlen : n - 2273 < OEIS_A103959_H1.wBlk_142.length := by
                    change n - 2273 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 2273 _ OEIS_A103959_H1.checkBlk_ok_142 (n - 2273) hlen
                  rw [show 2273 + (n - 2273) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 2289 < OEIS_A103959_H1.wBlk_143.length := by
                  change n - 2289 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 2289 _ OEIS_A103959_H1.checkBlk_ok_143 (n - 2289) hlen
                rw [show 2289 + (n - 2289) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
            · by_cases h_144_146 : n ≤ 2336
              · by_cases h_144_145 : n ≤ 2320
                · have hlen : n - 2305 < OEIS_A103959_H1.wBlk_144.length := by
                    change n - 2305 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 2305 _ OEIS_A103959_H1.checkBlk_ok_144 (n - 2305) hlen
                  rw [show 2305 + (n - 2305) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
                · have hlen : n - 2321 < OEIS_A103959_H1.wBlk_145.length := by
                    change n - 2321 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 2321 _ OEIS_A103959_H1.checkBlk_ok_145 (n - 2321) hlen
                  rw [show 2321 + (n - 2321) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 2337 < OEIS_A103959_H1.wBlk_146.length := by
                  change n - 2337 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 2337 _ OEIS_A103959_H1.checkBlk_ok_146 (n - 2337) hlen
                rw [show 2337 + (n - 2337) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
          · by_cases h_147_152 : n ≤ 2400
            · by_cases h_147_149 : n ≤ 2384
              · by_cases h_147_148 : n ≤ 2368
                · have hlen : n - 2353 < OEIS_A103959_H1.wBlk_147.length := by
                    change n - 2353 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 2353 _ OEIS_A103959_H1.checkBlk_ok_147 (n - 2353) hlen
                  rw [show 2353 + (n - 2353) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
                · have hlen : n - 2369 < OEIS_A103959_H1.wBlk_148.length := by
                    change n - 2369 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 2369 _ OEIS_A103959_H1.checkBlk_ok_148 (n - 2369) hlen
                  rw [show 2369 + (n - 2369) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 2385 < OEIS_A103959_H1.wBlk_149.length := by
                  change n - 2385 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 2385 _ OEIS_A103959_H1.checkBlk_ok_149 (n - 2385) hlen
                rw [show 2385 + (n - 2385) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
            · by_cases h_150_152 : n ≤ 2432
              · by_cases h_150_151 : n ≤ 2416
                · have hlen : n - 2401 < OEIS_A103959_H1.wBlk_150.length := by
                    change n - 2401 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 2401 _ OEIS_A103959_H1.checkBlk_ok_150 (n - 2401) hlen
                  rw [show 2401 + (n - 2401) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
                · have hlen : n - 2417 < OEIS_A103959_H1.wBlk_151.length := by
                    change n - 2417 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 2417 _ OEIS_A103959_H1.checkBlk_ok_151 (n - 2417) hlen
                  rw [show 2417 + (n - 2417) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 2433 < OEIS_A103959_H1.wBlk_152.length := by
                  change n - 2433 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 2433 _ OEIS_A103959_H1.checkBlk_ok_152 (n - 2433) hlen
                rw [show 2433 + (n - 2433) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
        · by_cases h_153_164 : n ≤ 2544
          · by_cases h_153_158 : n ≤ 2496
            · by_cases h_153_155 : n ≤ 2480
              · by_cases h_153_154 : n ≤ 2464
                · have hlen : n - 2449 < OEIS_A103959_H1.wBlk_153.length := by
                    change n - 2449 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 2449 _ OEIS_A103959_H1.checkBlk_ok_153 (n - 2449) hlen
                  rw [show 2449 + (n - 2449) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
                · have hlen : n - 2465 < OEIS_A103959_H1.wBlk_154.length := by
                    change n - 2465 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 2465 _ OEIS_A103959_H1.checkBlk_ok_154 (n - 2465) hlen
                  rw [show 2465 + (n - 2465) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 2481 < OEIS_A103959_H1.wBlk_155.length := by
                  change n - 2481 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 2481 _ OEIS_A103959_H1.checkBlk_ok_155 (n - 2481) hlen
                rw [show 2481 + (n - 2481) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
            · by_cases h_156_158 : n ≤ 2528
              · by_cases h_156_157 : n ≤ 2512
                · have hlen : n - 2497 < OEIS_A103959_H1.wBlk_156.length := by
                    change n - 2497 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 2497 _ OEIS_A103959_H1.checkBlk_ok_156 (n - 2497) hlen
                  rw [show 2497 + (n - 2497) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
                · have hlen : n - 2513 < OEIS_A103959_H1.wBlk_157.length := by
                    change n - 2513 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 2513 _ OEIS_A103959_H1.checkBlk_ok_157 (n - 2513) hlen
                  rw [show 2513 + (n - 2513) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 2529 < OEIS_A103959_H1.wBlk_158.length := by
                  change n - 2529 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 2529 _ OEIS_A103959_H1.checkBlk_ok_158 (n - 2529) hlen
                rw [show 2529 + (n - 2529) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
          · by_cases h_159_164 : n ≤ 2592
            · by_cases h_159_161 : n ≤ 2576
              · by_cases h_159_160 : n ≤ 2560
                · have hlen : n - 2545 < OEIS_A103959_H1.wBlk_159.length := by
                    change n - 2545 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 2545 _ OEIS_A103959_H1.checkBlk_ok_159 (n - 2545) hlen
                  rw [show 2545 + (n - 2545) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
                · have hlen : n - 2561 < OEIS_A103959_H1.wBlk_160.length := by
                    change n - 2561 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 2561 _ OEIS_A103959_H1.checkBlk_ok_160 (n - 2561) hlen
                  rw [show 2561 + (n - 2561) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 2577 < OEIS_A103959_H1.wBlk_161.length := by
                  change n - 2577 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 2577 _ OEIS_A103959_H1.checkBlk_ok_161 (n - 2577) hlen
                rw [show 2577 + (n - 2577) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
            · by_cases h_162_164 : n ≤ 2624
              · by_cases h_162_163 : n ≤ 2608
                · have hlen : n - 2593 < OEIS_A103959_H1.wBlk_162.length := by
                    change n - 2593 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 2593 _ OEIS_A103959_H1.checkBlk_ok_162 (n - 2593) hlen
                  rw [show 2593 + (n - 2593) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
                · have hlen : n - 2609 < OEIS_A103959_H1.wBlk_163.length := by
                    change n - 2609 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 2609 _ OEIS_A103959_H1.checkBlk_ok_163 (n - 2609) hlen
                  rw [show 2609 + (n - 2609) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 2625 < OEIS_A103959_H1.wBlk_164.length := by
                  change n - 2625 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 2625 _ OEIS_A103959_H1.checkBlk_ok_164 (n - 2625) hlen
                rw [show 2625 + (n - 2625) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
      · by_cases h_165_187 : n ≤ 2832
        · by_cases h_165_176 : n ≤ 2736
          · by_cases h_165_170 : n ≤ 2688
            · by_cases h_165_167 : n ≤ 2672
              · by_cases h_165_166 : n ≤ 2656
                · have hlen : n - 2641 < OEIS_A103959_H1.wBlk_165.length := by
                    change n - 2641 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 2641 _ OEIS_A103959_H1.checkBlk_ok_165 (n - 2641) hlen
                  rw [show 2641 + (n - 2641) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
                · have hlen : n - 2657 < OEIS_A103959_H1.wBlk_166.length := by
                    change n - 2657 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 2657 _ OEIS_A103959_H1.checkBlk_ok_166 (n - 2657) hlen
                  rw [show 2657 + (n - 2657) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 2673 < OEIS_A103959_H1.wBlk_167.length := by
                  change n - 2673 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 2673 _ OEIS_A103959_H1.checkBlk_ok_167 (n - 2673) hlen
                rw [show 2673 + (n - 2673) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
            · by_cases h_168_170 : n ≤ 2720
              · by_cases h_168_169 : n ≤ 2704
                · have hlen : n - 2689 < OEIS_A103959_H1.wBlk_168.length := by
                    change n - 2689 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 2689 _ OEIS_A103959_H1.checkBlk_ok_168 (n - 2689) hlen
                  rw [show 2689 + (n - 2689) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
                · have hlen : n - 2705 < OEIS_A103959_H1.wBlk_169.length := by
                    change n - 2705 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 2705 _ OEIS_A103959_H1.checkBlk_ok_169 (n - 2705) hlen
                  rw [show 2705 + (n - 2705) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 2721 < OEIS_A103959_H1.wBlk_170.length := by
                  change n - 2721 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 2721 _ OEIS_A103959_H1.checkBlk_ok_170 (n - 2721) hlen
                rw [show 2721 + (n - 2721) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
          · by_cases h_171_176 : n ≤ 2784
            · by_cases h_171_173 : n ≤ 2768
              · by_cases h_171_172 : n ≤ 2752
                · have hlen : n - 2737 < OEIS_A103959_H1.wBlk_171.length := by
                    change n - 2737 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 2737 _ OEIS_A103959_H1.checkBlk_ok_171 (n - 2737) hlen
                  rw [show 2737 + (n - 2737) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
                · have hlen : n - 2753 < OEIS_A103959_H1.wBlk_172.length := by
                    change n - 2753 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 2753 _ OEIS_A103959_H1.checkBlk_ok_172 (n - 2753) hlen
                  rw [show 2753 + (n - 2753) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 2769 < OEIS_A103959_H1.wBlk_173.length := by
                  change n - 2769 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 2769 _ OEIS_A103959_H1.checkBlk_ok_173 (n - 2769) hlen
                rw [show 2769 + (n - 2769) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
            · by_cases h_174_176 : n ≤ 2816
              · by_cases h_174_175 : n ≤ 2800
                · have hlen : n - 2785 < OEIS_A103959_H1.wBlk_174.length := by
                    change n - 2785 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 2785 _ OEIS_A103959_H1.checkBlk_ok_174 (n - 2785) hlen
                  rw [show 2785 + (n - 2785) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
                · have hlen : n - 2801 < OEIS_A103959_H1.wBlk_175.length := by
                    change n - 2801 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 2801 _ OEIS_A103959_H1.checkBlk_ok_175 (n - 2801) hlen
                  rw [show 2801 + (n - 2801) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 2817 < OEIS_A103959_H1.wBlk_176.length := by
                  change n - 2817 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 2817 _ OEIS_A103959_H1.checkBlk_ok_176 (n - 2817) hlen
                rw [show 2817 + (n - 2817) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
        · by_cases h_177_187 : n ≤ 2928
          · by_cases h_177_182 : n ≤ 2880
            · by_cases h_177_179 : n ≤ 2864
              · by_cases h_177_178 : n ≤ 2848
                · have hlen : n - 2833 < OEIS_A103959_H1.wBlk_177.length := by
                    change n - 2833 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 2833 _ OEIS_A103959_H1.checkBlk_ok_177 (n - 2833) hlen
                  rw [show 2833 + (n - 2833) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
                · have hlen : n - 2849 < OEIS_A103959_H1.wBlk_178.length := by
                    change n - 2849 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 2849 _ OEIS_A103959_H1.checkBlk_ok_178 (n - 2849) hlen
                  rw [show 2849 + (n - 2849) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 2865 < OEIS_A103959_H1.wBlk_179.length := by
                  change n - 2865 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 2865 _ OEIS_A103959_H1.checkBlk_ok_179 (n - 2865) hlen
                rw [show 2865 + (n - 2865) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
            · by_cases h_180_182 : n ≤ 2912
              · by_cases h_180_181 : n ≤ 2896
                · have hlen : n - 2881 < OEIS_A103959_H1.wBlk_180.length := by
                    change n - 2881 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 2881 _ OEIS_A103959_H1.checkBlk_ok_180 (n - 2881) hlen
                  rw [show 2881 + (n - 2881) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
                · have hlen : n - 2897 < OEIS_A103959_H1.wBlk_181.length := by
                    change n - 2897 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 2897 _ OEIS_A103959_H1.checkBlk_ok_181 (n - 2897) hlen
                  rw [show 2897 + (n - 2897) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 2913 < OEIS_A103959_H1.wBlk_182.length := by
                  change n - 2913 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 2913 _ OEIS_A103959_H1.checkBlk_ok_182 (n - 2913) hlen
                rw [show 2913 + (n - 2913) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
          · by_cases h_183_187 : n ≤ 2976
            · by_cases h_183_185 : n ≤ 2960
              · by_cases h_183_184 : n ≤ 2944
                · have hlen : n - 2929 < OEIS_A103959_H1.wBlk_183.length := by
                    change n - 2929 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 2929 _ OEIS_A103959_H1.checkBlk_ok_183 (n - 2929) hlen
                  rw [show 2929 + (n - 2929) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
                · have hlen : n - 2945 < OEIS_A103959_H1.wBlk_184.length := by
                    change n - 2945 < 16; omega
                  have hchk := OEIS_A103959_H1.checkBlk_sound 2945 _ OEIS_A103959_H1.checkBlk_ok_184 (n - 2945) hlen
                  rw [show 2945 + (n - 2945) = n by omega] at hchk
                  exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 2961 < OEIS_A103959_H1.wBlk_185.length := by
                  change n - 2961 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 2961 _ OEIS_A103959_H1.checkBlk_ok_185 (n - 2961) hlen
                rw [show 2961 + (n - 2961) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
            · by_cases h_186_187 : n ≤ 2992
              · have hlen : n - 2977 < OEIS_A103959_H1.wBlk_186.length := by
                  change n - 2977 < 16; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 2977 _ OEIS_A103959_H1.checkBlk_ok_186 (n - 2977) hlen
                rw [show 2977 + (n - 2977) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
              · have hlen : n - 2993 < OEIS_A103959_H1.wBlk_187.length := by
                  change n - 2993 < 8; omega
                have hchk := OEIS_A103959_H1.checkBlk_sound 2993 _ OEIS_A103959_H1.checkBlk_ok_187 (n - 2993) hlen
                rw [show 2993 + (n - 2993) = n by omega] at hchk
                exact OEIS_A103959_H1.checkWit_sound hn1 hn2 hchk
